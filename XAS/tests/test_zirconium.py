"""CI never opens Aichi records. Sealing and score tests use artificial channels."""
import io
import json
import unittest
from unittest.mock import MagicMock, patch

import numpy as np

from experiments import zirconium as z


def fixture():
    # Include both endpoints, a row between the two windows and guard points.
    x = np.array([17900., 17947.6, 18000., 18097.6, 18500., 18897.6, 18950., 18997.6, 19050.])
    return z.Inputs(x, np.full(x.size, 2.), np.full(x.size, 3.), x, np.full(x.size, 4.))


def fake_theory(energies):
    return {k: np.zeros_like(e) for k, e in energies.items()}, {"simulation": "fixture"}


class Zirconium(unittest.TestCase):
    def test_predict_columns_do_not_decode_reference(self):
        # A sentinel deliberately cannot be converted to floating point.
        raw = b"0 6.1 3 4 7 sealed\n0 6.0 3 4 8 sealed\n"
        a = z._predict_columns(io.BytesIO(raw), 3951)
        self.assertEqual(a.tolist(), [[6.1, 7.], [6., 8.]])
        with self.assertRaises(ValueError):
            z._predict_columns(io.BytesIO(raw), 3950)
        with self.assertRaises(ValueError):
            z._predict_columns(io.BytesIO(raw), 3952)

    def test_target_reader_never_reads_entire_file_in_prediction(self):
        header = b"header\n" * 13 + b"Offset 0 0 4289.300 9161.100 8836.300\n"
        raw = header + b"0 6.1 3 4 7 sealed\n0 6.0 3 4 8 sealed\n"
        target = MagicMock()
        target.open.return_value = io.BytesIO(raw)
        target.read_bytes.side_effect = AssertionError("target file read in full")
        fake = z.RECORDS[3951]._replace(header=z.sha256(header).hexdigest())
        with (patch.object(z, '_data_path', return_value=target),
              patch.dict(z.RECORDS, {3951: fake}), patch.object(z, 'N_ROWS', 2)):
            e, i1 = z._read(None, 3951)
            self.assertGreater(e[1], e[0])
            self.assertEqual(i1.tolist(), [7., 8.])
            target.read_bytes.assert_not_called()

    def test_opening_invalid_file_fails_before_score_parsing(self):
        target = MagicMock()
        target.read_bytes.return_value = b"changed"
        with (patch.object(z, '_data_path', return_value=target), patch.object(np, 'loadtxt') as parser):
            with self.assertRaises(ValueError):
                z._open_target(None)
            parser.assert_not_called()

    def test_reject_missing_window_coverage(self):
        data = fixture()
        for field in ['energy', 'blank_energy']:
            for idx, value in [(0, 17960.), (-1, 18990.)]:
                bad = data._replace(**{field: getattr(data, field).copy()})
                getattr(bad, field)[idx] = value
                with self.assertRaises(ValueError):
                    z._validate(bad)

    def test_explicit_no_extrapolation(self):
        x = np.array([17960., 18220., 18600., 19000.])
        with self.assertRaises(ValueError):
            z._validate(fixture()._replace(blank_energy=x, blank_i1=np.ones(4), blank_i2=np.ones(4)))

    def test_invalid_values_and_duplicate_energy(self):
        for field in fixture()._fields:
            for value in (0., np.nan):
                d = fixture()
                getattr(d, field)[1] = value
                with self.assertRaises(ValueError):
                    z._validate(d)
        d = fixture()
        d.energy[1] = d.energy[0]
        with self.assertRaises(ValueError):
            z._validate(d)

    def test_physics_and_window_units(self):
        x = np.array([17947.6, 18097.6, 18897.6, 18997.6])
        self.assertEqual(z.select(x)['near_edge'].tolist(), [True, False, False, False])
        self.assertEqual(z.select(x)['far_edge'].tolist(), [False, False, True, False])
        sigma = np.array([0., 1.e-2])
        self.assertAlmostEqual(z.transmission(sigma)[0], 1.)
        self.assertAlmostEqual(z.transmission(sigma)[1], np.exp(-6.02214076e23*6.506*.002/91.222*1.e-20))
        with self.assertRaises(ValueError):
            z.transmission(np.array([-.01]))

    def test_packet_and_scores(self):
        data = fixture()
        with (patch.object(z, '_inputs', return_value=data),
              patch.object(z, '_cross_sections', side_effect=fake_theory),
              patch.object(z, '_open_target', return_value=np.arange(1., 10.)) as opener):
            packet, public = z.predict(None)
            opener.assert_not_called()
            digest = public['packet_sha256']
            self.assertEqual(z.sha256(z.canonical(packet)).hexdigest(), digest)
            self.assertEqual(packet['predictions']['near_edge']['row_index'], [1, 2])
            self.assertEqual(packet['predictions']['far_edge']['predicted_I2'], [6., 6.])
            recovered = json.loads(z.canonical(packet))
            result = z.reveal(None, recovered, expected_sha256=digest)
            opener.assert_called_once()
            self.assertEqual(result['windows']['near_edge']['mean_absolute_relative_error'], 1.5)
            self.assertAlmostEqual(result['windows']['far_edge']['signed_mean_relative_error'], -.5/7)
            for report in (public, result):
                for field in ('observed_I2', 'predicted_I2', 'row_index'):
                    self.assertNotIn(field, z.canonical(report).decode())

    def test_hash_and_upstream_inputs_critical_before_open(self):
        data = fixture()
        with (patch.object(z, '_inputs', return_value=data),
              patch.object(z, '_cross_sections', side_effect=fake_theory),
              patch.object(z, '_open_target') as opener):
            packet, public = z.predict(None)
            digest = public['packet_sha256']
            edited = json.loads(z.canonical(packet))
            edited['predictions']['near_edge']['predicted_I2'][0] = 99.
            for altered, expected in ((edited, digest), (packet, '0'*64)):
                with self.assertRaises(ValueError):
                    z.reveal(None, altered, expected_sha256=expected)
            data.i1[0] += 1.
            with self.assertRaises(ValueError):
                z.reveal(None, packet, expected_sha256=digest)
            opener.assert_not_called()

    def test_disallow_curves_in_repository_before_open(self):
        from pathlib import Path
        with (patch.object(z, '_inputs', return_value=fixture()),
              patch.object(z, '_cross_sections', side_effect=fake_theory),
              patch.object(z, '_open_target') as opener):
            packet, public = z.predict(None)
            with self.assertRaises(ValueError):
                z.reveal(None, packet, expected_sha256=public['packet_sha256'],
                         local_points=Path(__file__).with_suffix('.json'))
            opener.assert_not_called()

    def test_reject_wrong_row_selection_even_with_new_digest(self):
        with (patch.object(z, '_inputs', return_value=fixture()),
              patch.object(z, '_cross_sections', side_effect=fake_theory),
              patch.object(z, '_open_target') as opener):
            packet, _ = z.predict(None)
            packet['predictions']['far_edge']['row_index'][0] += 1
            with self.assertRaises(ValueError):
                z.reveal(None, packet, expected_sha256=z.sha256(z.canonical(packet)).hexdigest())
            opener.assert_not_called()

    def test_invalid_observation_is_not_dropped(self):
        target = np.ones(9)
        target[1] = 0.
        with (patch.object(z, '_inputs', return_value=fixture()),
              patch.object(z, '_cross_sections', side_effect=fake_theory),
              patch.object(z, '_open_target', return_value=target)):
            packet, public = z.predict(None)
            with self.assertRaises(ValueError):
                z.reveal(None, packet, expected_sha256=public['packet_sha256'])

    def test_smooth_non_k_and_rejection(self):
        window = z.WINDOWS['near_edge']
        x = np.linspace(*window, 4)
        smooth = lambda q: 1. + (q/18000.)**2
        values, err = z._interpolate(smooth, window, x)
        self.assertLess(err, 1.e-10)
        self.assertTrue(np.allclose(values, smooth(x)))
        with self.assertRaises(ValueError):
            z._interpolate(lambda q: 2. + np.sin(q), window, x)
