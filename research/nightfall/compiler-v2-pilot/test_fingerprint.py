import tempfile
import unittest
from pathlib import Path
from fingerprint import fingerprint

class FingerprintTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.put("Core.lean", "def x := 1")
        self.put("Endpoint.lean", "import Core")
        self.put("lake-manifest.json", "{}")

    def put(self, name, data):
        p = self.root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(data)

    def digest(self):
        return fingerprint(self.root)["sha256"]

    def test_repeat(self):
        self.assertEqual(self.digest(), self.digest())

    def test_dependency_change(self):
        old = self.digest()
        self.put("Core.lean", "def x := 2")
        self.assertNotEqual(old, self.digest())

    def test_manifest_change(self):
        old = self.digest()
        self.put("lake-manifest.json", '{"packages":[]}')
        self.assertNotEqual(old, self.digest())

    def test_build_outputs_ignored(self):
        old = self.digest()
        self.put(".lake/build/Endpoint.olean", "fake")
        self.assertEqual(old, self.digest())

    def test_removed_input(self):
        old = self.digest()
        (self.root / "Core.lean").unlink()
        self.assertNotEqual(old, self.digest())

    def test_added_input(self):
        old = self.digest()
        self.put("New.lean", "def y := 2")
        self.assertNotEqual(old, self.digest())

    def test_symlink_rejected(self):
        (self.root / "alias.lean").symlink_to("Core.lean")
        with self.assertRaises(ValueError):
            self.digest()

if __name__ == "__main__":
    unittest.main()
