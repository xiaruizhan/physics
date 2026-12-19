import unittest
from experiments.energy_check import load, compute, FIXTURE, ROOT
from experiments.currents_check import summarize
from experiments.verify import same


class EvidenceTests(unittest.TestCase):
    def test_false_shortcuts(self):
        result = compute()
        self.assertIsNone(result['calibrated'])
        m = result['methods']['blas-fsr-scf']['systems']
        self.assertLess(m['Pd']['modes']['threshold']['mae'], result['systems']['Pd']['flat']['mae'])
        self.assertGreater(m['FeO']['modes']['threshold']['mae'], result['systems']['FeO']['flat']['mae'])
        self.assertLess(m['FeO']['modes']['electron']['mae'], result['systems']['FeO']['flat']['mae'])
        self.assertGreater(m['Pd']['modes']['threshold']['centroid_mae_eV'],
                           abs(m['Pd']['modes']['threshold']['centroid_bias_eV'])*10)
        self.assertEqual(sum(s['flagged_runs'] for r in result['methods'].values()
                             for s in r['systems'].values()),48)

    def test_reject_damaged_stencil(self):
        for field in ['xmu_sha256','patch','repeat_max']:
            f=load(FIXTURE)
            r=f['methods']['stock-fsr']['Pd']
            if field=='xmu_sha256':
                r[field][0]='missing'
            elif field=='patch':
                r[field][1]=[1.]*len(r[field][1])
            else:
                r[field]=1.
            with self.assertRaises(ValueError):
                compute(f)

    def test_no_leaking_reference_or_changing_target(self):
        v=load(ROOT/'results'/'currents.json')
        self.assertEqual(summarize(v),v['summary'])
        v['sample_prediction']=True
        with self.assertRaises(ValueError):
            summarize(v)
        v['sample_prediction']=False
        v['rows'][-1]['fingerprint']=v['calibration']['fingerprint']
        with self.assertRaises(ValueError):
            summarize(v)

    def test_fail_closed(self):
        for bad in [[1.], [1.,2.01], [1.,float("nan")], [1.,True]]:
            with self.assertRaises(ValueError):
                same([1.,2.],bad)
