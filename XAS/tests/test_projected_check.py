import copy
import unittest

import numpy as np

from experiments import projected_check as pc


class ProjectedCheck(unittest.TestCase):
    def test_matched_orders_without_fixture(self):
        k = np.array([1.01,1.35,1.09,1.41])
        levels = np.array([3,4,3,4])
        angle = {j:.3*np.sin(k*j) for j in range(-5,5) if j}
        t = {j:np.expm1(2j*a)/2 for j,a in angle.items()}
        d = {j:abs(j)*np.exp(1j*angle[j]) for j in (1,-2)}
        a,b = (pc.solve(mode,40,k,t,d,levels) for mode in pc.MODES)
        self.assertLess(pc.relative(a['values'],b['values']),1.e-10)
        for item in (a,b):
            self.assertLess(max(item['residual']),1.e-11)
            self.assertLess(max(item['flux']),1.e-11)
        with self.assertRaises(ValueError):
            pc.solve('cached',40,k,t,d,levels)

    def test_shape_and_unphysical_predictions(self):
        self.assertAlmostEqual(pc.relative([1.,2.1],[1.,2.]),.05)
        for bad in ([],[1.],[1.,0.],[1.,float('nan')],[1.,float('inf')]):
            with self.assertRaises(ValueError):
                pc.relative([1.,2.],bad)

    def test_order_and_ratio(self):
        self.assertEqual(pc.order(3),('angular','projected','projected','angular','angular','projected'))
        rows = [dict(mode=m,wall_s=x,peak_rss_bytes=8000,cpu_s=1.)
                for m,x in zip(pc.order(3),[8.,4.,5.,15.,10.,8.])]
        summary = pc.stats(rows)
        self.assertEqual(summary['paired_ratios'],[2.,3.,1.25])
        self.assertEqual(summary['median_paired_ratio'],2.)
        self.assertEqual(summary['ratio_of_medians'],2.)
        with self.assertRaises(ValueError):
            pc.stats(rows[:-1])
        with self.assertRaises(ValueError):
            pc.stats(rows[::-1])

    def test_worker_cannot_use_offline_files(self):
        for folder in (pc.ROOT/'results',pc.ROOT/'fixtures',pc.ROOT.parents[1]/'studies'):
            with self.assertRaises(RuntimeError):
                pc._guard('open',(str(folder/'prior.json'),'r',0))
        pc._guard('open',(str(pc.ROOT/'native/spinor.cpp'),'r',0))

    def test_grading_checks_actual_channels_and_grid(self):
        cut = np.full(640,4)
        unit = np.ones(640)
        p = dict(orders=cut,threshold_eV=18000.,values=unit,flux=0.*unit,residual=0.*unit)
        x = np.array([1.,2.])
        y = np.array([10.,20.])
        pred = {str(i):dict(energy_eV=x,prediction=[12.,18.]) for i in pc.cc.SCANS}
        data = dict(input_sha256={},physics={'Nb':p,'Zr':p},predictions=copy.deepcopy(pred))
        ref = dict(inputs={},plus=pred,fixed=pred,
                   physics={el:(cut,unit,unit) for el in ('Nb','Zr')},
                   rows={i:{'near_edge':(x,None,y)} for i in pc.cc.SCANS})
        row = pc.grade(data,ref)['runs']['3639']
        self.assertAlmostEqual(row['mare'],.15)
        self.assertEqual(row['same_order_rel'],0.)
        data['predictions']['3639']['energy_eV'] = x[::-1]
        with self.assertRaises(ValueError):
            pc.grade(data,ref)

    def test_public_evidence_and_counterexamples(self):
        report = pc.paths._saved('projected')
        pc.verify(report)
        for field,value in [('precomputed_child_input',True),('compile_timed',False),
                            ('postprocessing_timed',True),('native_rows',2607)]:
            with self.assertRaises(ValueError):
                pc.verify(dict(report) | {field:value})
        bad = copy.deepcopy(report)
        bad['summary']['median_paired_ratio'] *= 2
        with self.assertRaises(ValueError):
            pc.verify(bad)
        for key,value in [('wall_s',0.),('peak_rss_bytes',-100),('mode','cached')]:
            bad = copy.deepcopy(report)
            bad['samples'][0][key] = value
            with self.assertRaises(ValueError):
                pc.verify(bad)
        for field,value in [('max_flux',1.),('max_residual',1.),('same_order_rel',.01),
                            ('fixed12_rel',.1),('order_counts',[640]+[0]*9)]:
            bad = copy.deepcopy(report)
            bad['samples'][0]['physics']['Zr'][field] = value
            with self.assertRaises(ValueError):
                pc.verify(bad)
        for field,value in [('mare',0.),('rows',2),('same_order_rel',.1),('fixed12_rel',.1)]:
            bad = copy.deepcopy(report)
            bad['samples'][0]['runs']['3639'][field] = value
            with self.assertRaises(ValueError):
                pc.verify(bad)


if __name__=='__main__':
    unittest.main()
