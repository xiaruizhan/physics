"""Public coverage is a count of records, not a count of ground-truth structures."""
from collections import Counter
from pathlib import Path
import json
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import atlas_index as atlas


class Index(unittest.TestCase):
    def test_formula_and_scope(self):
        self.assertEqual(atlas.nominal("Cu(II)O"), "CuO")
        self.assertEqual(atlas.nominal("Fe₂O₃"), "Fe2O3")
        self.assertEqual(atlas.nominal("Fe3(PO4)2 8(H2O)"), "Fe3(PO4)2·8H2O")
        self.assertEqual(atlas.composition("Fe3(PO4)2·8H2O"), Counter(Fe=3, P=2, H=16, O=16))
        self.assertEqual(atlas.composition("Co"), Counter(Co=1))
        self.assertEqual(atlas.composition("CO"), Counter(C=1, O=1))
        for bad in ("126580", "test1", "inferred-00001", "Fe(OH", "Xy", "CuO_xH2O",
                    "Sample42", "FeO(0)", "FeO 25 °C", "Zr<script>", "Fe_note", "Ni4·"):
            self.assertFalse(atlas.nominal(bad), bad)
        self.assertEqual(atlas.channel("Fe", "L2/L3"), ("Fe", "L2,3"))
        self.assertEqual(atlas.channel("Fe", "K-BETA1,3"), ("Fe", ""))
        self.assertEqual(atlas.channel("unknown", "K"), ("", "K"))

    def test_site_occupancy(self):
        site = lambda element: {"species": [{"element": element, "occu": 1}]}
        self.assertEqual(atlas.from_sites([site("Au")] * 4, {}), "Au")
        self.assertEqual(atlas.from_sites([site("O"),site("Fe")] * 2, {}), "FeO")
        self.assertEqual(atlas.from_sites([{"species": [{"element": "C", "occu": .5}]}], {}), "")

    def test_all_primary_and_variant_counts(self):
        all_rows = atlas.query({})
        n = all_rows["totals"]
        self.assertEqual(n["indexed"], 684238 + 515096)
        self.assertEqual(n["experiment"], 9339)
        self.assertEqual(n["computed"], 1186422)
        self.assertEqual(n["mp"], 515096)
        self.assertEqual(n["records"] + n["metadata"] + n["review"] + n["eels"], n["indexed"])
        self.assertEqual((n["pairs"], n["confirmed"], n["variants"]), (1111, 72, 7202))
        self.assertEqual(all_rows["total"], n["formulas"])
        self.assertEqual(all_rows["facets"]["kind"]["mp"], 45965)
        unknown = atlas.query({"kind":"unknown"})
        self.assertEqual(unknown["total"], 1)
        self.assertEqual(unknown["rows"][0]["indexed"], n["unknown"])
        self.assertEqual(unknown["totals"]["formulas"], 0)
        self.assertFalse(unknown["facets"]["kind"].get("both"))

    def test_queries_and_paging(self):
        exact = atlas.query({"formula":"Fe₂O₃", "absorber":"fe", "edge":"K"})
        self.assertEqual(exact["total"], 1)
        entry = exact["rows"][0]
        self.assertEqual(entry["formula"], "Fe2O3")
        self.assertEqual(len(entry["groups"]), 1)
        self.assertGreater(entry["pairs"], 0)
        self.assertEqual(atlas.query({"formula":"Co", "element":"C"})["total"], 0)
        self.assertEqual(atlas.query({"formula":"Co", "element":"Co"})["total"], 1)
        opts = dict(sort="pairs", kind="both", element="Fe,O", edge="K", absorber="Fe")
        rows = atlas.query(opts)["rows"]
        self.assertGreaterEqual(len(rows), 4)
        self.assertEqual(rows[2:4], atlas.query(dict(opts, offset=2, limit=2))["rows"])
        self.assertTrue(all(r["experiment"] and r["computed"] for r in rows))
        for params in ({"limit":-1}, {"offset":-4}, {"sort":"fake"}, {"kind":"raw"}):
            with self.assertRaises(ValueError):
                atlas.query(params)

    def test_cross_edge_and_corruption(self):
        sample = {"FeO": {("Fe","K"):dict(mp=1), ("Fe","L2"):dict(experiment=1)},
                  "Co": {("Co","K"):dict(experiment=3,simulation=1)}}
        provenance = dict(mp=1,catalog=5,variantRows=0,sameLocator=0,pairRows=0)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            atlas.export(sample, provenance, directory)
            answer = atlas.query({"kind": "both"}, directory)
            self.assertEqual([r["formula"] for r in answer["rows"]], ["Co"])
            self.assertEqual(answer["rows"][0]["pairs"], 0)
            meta = directory / "manifest.json"
            good = json.loads(meta.read_text())
            meta.write_text(json.dumps(dict(good, locator="never publish")))
            with self.assertRaises(ValueError):
                atlas.read(directory)
            meta.write_text(json.dumps(good))
            with (directory / "index-0.js").open("a") as fp:
                fp.write("0")
            with self.assertRaises(ValueError):
                atlas.read(directory)

    def test_forbid_private_fields(self):
        with self.assertRaises(ValueError):
            atlas.pack({"FeO":{("Fe", "K"):{"experiment":1, "id":"raw"}}})
        with self.assertRaises(ValueError):
            atlas.validate([["private:01",[[0,1]]]], [["Fe","K"]])
        with self.assertRaises(ValueError):
            atlas.validate([["FeO",[[0,0,1,0,1,2]]]], [["Fe","K"]])


if __name__ == "__main__":
    unittest.main()
