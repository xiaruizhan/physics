"""Synthetic checks for PF 9809 provenance and the held-out Nb main chamber."""
from hashlib import sha256
from io import BytesIO
import json
import unittest
from unittest.mock import MagicMock, patch

import numpy as np

from experiments import pf_inputs as pf


class PFInputs(unittest.TestCase):
    def test_target_column_is_not_parsed(self):
        raw = b"0 6.1 1 4 sealed\r\n0 6.0 1 5 sealed\r\n\x1a"
        angle, nb_i0 = pf._predict_columns(BytesIO(raw), 3639)
        np.testing.assert_equal(angle, [6.1, 6.0])
        np.testing.assert_equal(nb_i0, [4., 5.])
        with self.assertRaises(ValueError):
            pf._predict_columns(BytesIO(raw), 3640)
        with self.assertRaises(ValueError):
            pf._predict_columns(BytesIO(raw), 3951)

    def test_comparator_uses_both_chambers_without_offset_change(self):
        raw = b"0 6.1 1 4 5\n0 6.0 1 5 6\n"
        angle, i0, i1 = pf._predict_columns(BytesIO(raw), 3640)
        np.testing.assert_equal(angle, [6.1, 6.0])
        np.testing.assert_equal(i0, [4., 5.])
        np.testing.assert_equal(i1, [5., 6.])

    def test_read_target_stream_avoids_full_file_digest(self):
        raw = b"0 6.1 1 4 sealed\n0 6.0 1 5 sealed\n"
        path = MagicMock()
        path.open.return_value = BytesIO(raw)
        path.read_bytes.side_effect = AssertionError("attempt to read target file")
        with (patch.object(pf, "_path", return_value=path),
              patch.object(pf, "_header"), patch.dict(pf.RECORDS, {
                  3639: pf.RECORDS[3639]._replace(rows=2)})):
            x, i0 = pf._read(None, 3639)
            self.assertGreater(x[1], x[0])
            np.testing.assert_equal(i0, [4., 5.])
            path.read_bytes.assert_not_called()

    def test_bad_header_prevents_any_column_parsing(self):
        path = MagicMock()
        path.open.return_value = BytesIO(b"wrong header\n" * 14)
        with (patch.object(pf, '_path', return_value=path),
              patch.object(pf, '_predict_columns') as parser):
            with self.assertRaises(ValueError):
                pf._read(None, 3639)
            parser.assert_not_called()

    def test_target_digest_is_checked_before_opening(self):
        path = MagicMock()
        path.read_bytes.return_value = b"altered file"
        with (patch.object(pf, '_path', return_value=path),
              patch.object(pf, '_metadata'), patch.object(np, 'loadtxt') as parser):
            with self.assertRaises(ValueError):
                pf.open_target(None)
            parser.assert_not_called()

    def test_open_once_from_verified_snapshot(self):
        path = MagicMock()
        raw = b"0 6.1 1 4 5\n0 6.0 1 5 6\n"
        path.read_bytes.return_value = raw
        replacement = pf.RECORDS[3639]._replace(file=sha256(raw).hexdigest(), rows=2)
        with (patch.object(pf, '_path', return_value=path),
              patch.object(pf, '_metadata'), patch.object(pf, '_header'),
              patch.dict(pf.RECORDS, {3639: replacement})):
            i1 = pf.open_target(None)
            np.testing.assert_equal(i1, [5., 6.])
            path.read_bytes.assert_called_once()

    def test_equal_native_energy_rows_preserved(self):
        angles = np.array([6.11, 6.10, 6.10, 6.09])
        energy = pf._energy(angles)
        self.assertEqual(energy.size, 4)
        self.assertEqual(energy[1], energy[2])
        self.assertGreater(energy[3], energy[2])
        self.assertGreater(energy[1], energy[0])

    def test_invalid_angle_and_zero_signal_rejected(self):
        for x in ([6., 6.], [0., 6.], [5., 6.], [90., 6.], [np.nan, 6.]):
            with self.assertRaises(ValueError):
                pf._energy(np.array(x))
        self.assertAlmostEqual(float(pf._energy(np.array([30., 29.]))[0]), 12398.41984332 / 3.13551)
        for v in ([1., np.nan], [1., 0.], [1., -2.], [1.]):
            with self.assertRaises(ValueError):
                pf._valid_readings(np.array(v), 2)

    def test_manifest_commits_every_allowed_input(self):
        sample = pf.Inputs(*(np.array([1., 2.]) for _ in range(5)))
        result = pf.manifest(sample)
        self.assertNotIn('nb_i1', json.dumps(result))
        self.assertEqual(set(result['predictor_sha256']), set(sample._fields))
        self.assertFalse(result['verified_response'])
        for key in sample._fields:
            other = sample._replace(**{key: np.array([1., 3.])})
            self.assertNotEqual(result['predictor_sha256'][key], pf.manifest(other)['predictor_sha256'][key])
