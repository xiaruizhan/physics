"""Synthetic provenance checks. No Atlas installation or external network."""
import json
from pathlib import Path
import unittest

from src.atlas import (parse_xdi, parse_9809, parse_source, summarize, verify,
                       duplicate_stats, digest_source, record_key)


def example(body, labels):
    header = '# Facility.name: APS\n# Beamline.name: 13-BM-D\n'
    return header + ''.join(f'# Column.{i}: {v}\n' for i,v in enumerate(labels, 1)) + body


class AtlasTests(unittest.TestCase):
    def test_measured_beam_not_database_country_and_order_not_assumed(self):
        t = example('10 6 8 2\n11 7 9 3\n12 8 10 4', ['energy eV','It','I0','Ir'])
        r = parse_xdi(t)
        self.assertEqual((r['facility'],r['channel']), ('APS','transmission'))
        self.assertEqual(r['quality'], 'detector_channels')
        self.assertIn('reference',r['observables'])
        other = example('10 8 6\n11 9 7\n12 10 8', ['energy','i0','itrans'])
        self.assertEqual(r['signal_sha256'],parse_xdi(other)['signal_sha256'])

    def test_mu_or_i0_alone_is_not_detector_pair(self):
        for label in ['mu','mutrans','i0','mufluor']:
            r = parse_xdi(example('1 0.1\n2 0.2\n3 0.3', ['energy',label]))
            self.assertNotEqual(r['quality'],'detector_channels')
        r = parse_xdi(example('1 1 0\n2 2 0\n3 3 0', ['energy','i0','itrans']))
        self.assertNotEqual(r['quality'],'detector_channels')

    def test_ambiguous_or_malformed_columns_not_promoted(self):
        for labels in [['energy','i0','it','itrans'],['energy','i0','i0','it']]:
            r = parse_xdi(example('1 2 3 4\n2 3 4 5\n3 4 5 6',labels))
            self.assertEqual(r['quality'],'review')
        r = parse_xdi(example('1 2 3\n2 3\n3 4 5',['energy','i0','it']))
        self.assertEqual(r['quality'],'review')

    def test_raw_9809_and_points_check(self):
        text = ('9809  KEK-PF BL9C\nSerial#foo\n'
                'Mono : Si(111) D= 3.13551 A\n'
                'BL9C Transmission( 2) Repetition= 1 Points= 3\n'
                ' Angle(c) Angle(o) time/s 2 3\n Mode 0 0 1 2\n'
                ' Offset 0 0 1 2\n 9 9 1 40 8\n 8 8 1 50 9\n 7 7 1 60 10\n')
        r = parse_9809(text)
        self.assertEqual((r['quality'],r['channel']), ('detector_channels','transmission'))
        self.assertEqual(r['serial'],'foo')
        self.assertEqual(parse_9809(text+'\n\x1a')['quality'],'detector_channels')
        self.assertEqual(parse_9809(text.replace('Transmission','Fluorescence'))['quality'],'review')
        self.assertEqual(parse_9809(text.replace('Points= 3','Points= 2'))['quality'],'review')

    def test_no_binary_promotion_or_duplicate_by_container(self):
        r = parse_source('test.npz',b'PK...',{})
        self.assertEqual(r['quality'],'review')
        rows = [dict(id=str(i),dataset=d,sha256='a'*64,selector=k)
                for i,(d,k) in enumerate([('a','x1'),('a','x2'),('b','x1')])]
        d = duplicate_stats(rows)
        self.assertEqual((d['groups'],d['excess_records'],d['cross_dataset_groups']),(1,1,1))
        self.assertNotEqual(record_key(rows[0]),record_key(rows[1]))

    def test_rejected_digest_and_path_escape(self):
        here = Path(__file__).resolve()
        with self.assertRaises(ValueError):
            digest_source(here.parent, here.name,'f'*64)
        with self.assertRaises(ValueError):
            digest_source(here.parent, '../src/atlas.py')

    def test_margins_fail_closed(self):
        out = summarize([dict(id='a',dataset='db',technique='XAS',status='metadata',
                              quality='review',format='unknown',channel='unknown',
                              form='unknown',facility='',structure='unassigned',
                              observables=[],candidates=[],links=[],upstream=[])])
        verify(out)
        out['counts']['with_channels'] += 1
        with self.assertRaises(ValueError):
            verify(out)

    def test_specslab_requires_current_and_excitation_on_same_grid(self):
        text = ('# Created by: SpecsLab\n# ColumnLabels: energy Excitation Energy [eV]\n'
                '1 345\n2 346\n3 347\n# ColumnLabels: energy TEY [A]\n'
                '1 1e-8\n2 4e-8\n3 9e-8\n')
        item = parse_source('export.xy',text.encode(),{})
        self.assertEqual(item['quality'],'detector_signal')
        bad = text.replace('3 9e-8','4 9e-8')
        self.assertEqual(parse_source('export.xy',bad.encode(),{})['quality'],'review')

    def test_reference_member_is_not_a_sample_and_no_silent_inflation(self):
        members = [dict(sha256='a'*64,format='9809',quality='detector_channels',
                        facility='SPring-8',role='reference')]
        main = dict(id='japan:sample',dataset='japan',technique='XAS',status='curve',
                    quality='spectrum',format='TXT',channel='spectrum',form='scan',
                    facility='SPring-8',structure='unassigned',observables=[],
                    candidates=[],links=[],upstream=members)
        out = summarize([main,dict(main,id='ancillary',technique='EELS',upstream=[])])
        self.assertEqual(out['counts']['xas'],1)
        self.assertEqual(out['counts']['with_channels'],0)
        self.assertEqual(out['upstream']['additional_detector_files'],1)
        self.assertEqual(out['upstream']['additional_sample_records'],0)
        members[0]['role']='sample'
        out = summarize([main])
        self.assertEqual(out['upstream']['additional_sample_records'],1)
        self.assertEqual(out['counts']['with_channels'],0)

    def test_frozen_public_report(self):
        f = Path(__file__).resolve().parents[1]/'results'/'atlas.json'
        report = json.loads(f.read_text())
        verify(report)
        self.assertNotIn('path', report)
        self.assertNotIn('sha256', report)
        report['duplicates']['exact']['excess_records'] += 1
        with self.assertRaises(ValueError):
            verify(report)
