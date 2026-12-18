"""Public tests of the FEFF map. No executable, licensed archive or traces required."""
from copy import deepcopy
from pathlib import Path
from statistics import median
import json
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
import build
import software as sw


class SoftwareMap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs=build.compile_data()
        cls.raw=sw.read(sw.ROOT/'catalog/software.json')
        cls.graph=sw.load_software(sw.ROOT,cls.inputs)
        cls.nodes=sw.indexed(cls.graph['stages'])

    def test_index_coverage_and_shared_declarations(self):
        counts=self.graph['counts']
        self.assertEqual(counts['processes'],12)
        self.assertEqual(counts['replays'],16)
        self.assertGreaterEqual(counts['routines'],161)
        self.assertGreater(counts['calls'],counts['routines'])
        self.assertGreaterEqual(counts['files'],134)
        self.assertGreaterEqual(counts['artifacts'],29)
        self.assertGreaterEqual(counts['edges'],59)
        contexts=sw.find_routine(self.graph,'GGLU')
        self.assertEqual({c['stage'] for c in contexts},{'pot','fms'})
        final=next(c for c in contexts if c['stage']=='fms')
        self.assertEqual([c['id'] for c in final['chain']],['ffmod3','fmstot','fms','gglu'])
        self.assertEqual(sw.find_routine(self.graph,'not_a_routine'),[])
        self.assertEqual(sw.verify_sources(self.graph),len(sw.HOST_FILES))

    def test_cpp_boundary_and_scoped_implementation(self):
        native,=sw.find_routine(self.graph,'ofp_schur_')
        self.assertEqual(native['stage'],'fms')
        impl=native['implementation']
        self.assertEqual(impl['source'],'engine/embedding.cpp')
        self.assertEqual(impl['models'],['M03','M06','M08'])
        self.assertEqual(impl['interface']['caller'],'FMS/gglu.f90')
        self.assertEqual(impl['interface']['test'],'engine/test_schur.py')
        self.assertTrue(all(i['binary']=='blas/pot' for i in self.nodes['pot']['implementations']))
        for t in self.graph['traces']:
            if t['model'] in impl['models']:
                self.assertEqual(t['energies'],t['solves'])
                self.assertGreater(t['dimensions'][0],t['dimensions'][1])
            else:
                self.assertFalse(t['solves'])

    def test_distinguish_no_paths_and_inactive_processes(self):
        self.assertEqual({k for k,n in self.nodes.items() if n['state']=='empty'},{'path','genfmt'})
        self.assertEqual({k for k,n in self.nodes.items() if n['state']=='disabled'},
                         {'screen','opconsat','sfconv'})
        for trace in self.graph['traces']:
            self.assertEqual(trace['paths'],0)
            self.assertGreater(trace['atoms'],0)
        self.assertEqual(self.nodes['fms']['impact'],dict(direct=['mkgtr'],
                         downstream=['mkgtr','ff2x'],conditional=['sfconv']))
        self.assertNotIn('screen',self.nodes['pot']['impact']['downstream'])
        self.assertIn('screen',self.nodes['pot']['impact']['conditional'])
        self.assertEqual(self.nodes['path']['impact']['downstream'],['genfmt','ff2x'])
        self.assertIn('spectrum',self.nodes['sfconv']['inputs'])

    def test_replays_are_separate_from_measurement(self):
        model=sw.indexed(self.inputs['models'])['M08']
        for system,record in model['systems'].items():
            t,=[r for r in self.graph['traces'] if r['system']==system and r['model']==model['id']]
            self.assertEqual(t['xmu'],record['trials'][0]['xmu'])
            self.assertGreater(t['updates'],t['iterations'])
            self.assertEqual(t['updates'],len(record['trials'][0]['scf']))
            self.assertEqual(t['updates'],t['iterations']+t['restarts'])
            self.assertEqual(len(self.nodes['pot']['timing'][model['id']][system]['runs']),3)
        self.assertTrue(self.nodes['fms']['warnings'])

    def test_pairing_and_aggregation(self):
        stage=self.nodes['fms']
        matched=sw.indexed(self.inputs['models'])
        for row in stage['comparisons']:
            v,b=matched[row['model']],matched[row['baseline']]
            self.assertEqual(b['components']['response'],'blas')
            for name,value in b['components'].items():
                if name!='response':
                    self.assertEqual(v['components'][name],value)
            systems=list(v['systems']) if row['system']=='all' else [row['system']]
            def elapsed(m,i):
                return sum(m['systems'][system]['trials'][i]['stages']['fms'] for system in systems)
            ratios=[elapsed(b,i)/elapsed(v,i) for i in range(3)]
            self.assertEqual(row['seconds'],median(elapsed(v,i) for i in range(3)))
            self.assertEqual(row['ratio'],median(ratios))
            self.assertEqual(row['fasterTrials'],sum(i>1 for i in ratios))
            self.assertEqual(row['wallRatio'],median(row['wallRatios']))
            self.assertEqual(row['range'],[min(ratios),max(ratios)])
            self.assertEqual(row['withinTolerance'],row['spectrumMax']<=2e-5)
        observed=next(r for r in stage['comparisons'] if r['model']=='M06' and r['system']=='FeO')
        self.assertTrue(observed['range'][0]<1<observed['range'][1])
        self.assertNotAlmostEqual(observed['wallRatio'],observed['ratio'])

    def test_incompatible_cohorts_do_not_compare(self):
        group=deepcopy(self.inputs['models'])
        group[0]['machine']='different'
        with self.assertRaisesRegex(ValueError,'solver control'):
            sw.match_kernels(group,self.nodes['fms']['timing'])

    def test_corruptions_rejected(self):
        def rejected(path,value):
            raw=deepcopy(self.raw)
            node=raw
            for part in path[:-1]:
                node=node[part]
            node[path[-1]]=value
            with self.subTest(path=path),self.assertRaises(ValueError):
                sw.validate(raw,self.inputs)
        f=sw.MODULES.index('fms')
        rejected(['stages',f,'calls',2,'parent'],'fms_read')
        rejected(['stages',f,'calls',1,'via'],0)
        rejected(['stages',f,'calls',0,'line'],100000)
        rejected(['stages',f,'implementations',2,'sha256'],'0'*64)
        rejected(['stages',f,'implementations',2,'models'],['M01'])
        rejected(['stages',f,'implementations',2,'interface','caller'],'POT/scmt.f90')
        rejected(['stages',f,'implementations',2,'interface','inputs',0],'<tag>')
        rejected(['stages',f,'inputs',0],'spectrum')
        rejected(['stages',f,'outputs'],['phase'])
        rejected(['stages',f,'state'],'disabled')
        rejected(['edges',0,'branch'],'invalid')
        rejected(['sources',0,'file'],'../unversioned.f90')
        rejected(['traces',0,'xmu'],'0'*64)
        rejected(['traces',0,'paths'],1)
        rejected(['traces',0,'updates'],90)
        rejected(['traces',0,'solves'],90)
        rejected(['traces'],self.raw['traces'][:-1])
        rejected(['summary'],'unsafe file://local')
        rejected(['runtime'],'non-finite value <script>')
        rejected(['links',0,'url'],'https://invalid.example/')

    def test_export_has_no_local_paths_or_source_blobs(self):
        raw=json.dumps(self.graph)
        for s in ['file://','/home/','/Users/','.sqlite','.xdi','subroutine ','#include ']:
            self.assertNotIn(s,raw)
        for source in self.graph['sources']:
            self.assertEqual(set(source),{'file','sha256','lines'})


if __name__=='__main__':
    unittest.main()
