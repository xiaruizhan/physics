"""Exercise the same relative Git paths and version boundaries as Pages PRs."""
import pathlib
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "tools"))
import protect_registry


class VersionHistory(unittest.TestCase):
    def test_immutable_parent_allows_separate_new_version(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp) / "calculation"
            root.mkdir()

            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.email=fixture@example.org", "-c", "user.name=Test",
                     "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *args],
                    cwd=tmp, stderr=subprocess.DEVNULL, text=True,
                ).strip()

            def snapshot():
                git("add", ".")
                git("commit", "-qm", "fixture")
                return git("rev-parse", "HEAD")

            def write(path):
                file = root / path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text("{}\n")
                return file

            git("init", "-q")
            write("contributions/base/manifest.json")
            original = write("research/records/result.json")
            base = snapshot()
            write("contributions/next/manifest.json")
            write("contributions/next/src/main.py")
            snapshot()
            self.assertEqual(protect_registry.check(base, root), (2, 2))

            extra = write("contributions/base/new.file")
            snapshot()
            with self.assertRaisesRegex(ValueError, "new.file"):
                protect_registry.check(base, root)
            extra.unlink()
            original.write_text('{"status":"changed"}\n')
            snapshot()
            with self.assertRaisesRegex(ValueError, "result.json"):
                protect_registry.check(base, root)
            original.rename(original.with_name("replacement.json"))
            snapshot()
            with self.assertRaisesRegex(ValueError, "result.json"):
                protect_registry.check(base, root)
