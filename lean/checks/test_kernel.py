"""Exercise Dependencies.lean on isolated valid and intentionally invalid modules.

Run with python checks/test_kernel.py in the Lean project. Only Lean's
standard library is required. No example enters the proof library.
"""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class DependencyAudit(unittest.TestCase):
    def setUp(self):
        build = ROOT / ".lake"
        build.mkdir(exist_ok=True)
        temp = tempfile.TemporaryDirectory(dir=build, prefix="audit-test-")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "checks").mkdir()
        (self.root / "lakefile.toml").write_text('name = "AuditTest"\n', encoding="utf-8")
        shutil.copyfile(ROOT / "lean-toolchain", self.root / "lean-toolchain")
        shutil.copyfile(ROOT / "checks/Dependencies.lean", self.root / "checks/Dependencies.lean")

    def lean(self, *args):
        env = dict(os.environ, LEAN_PATH=str(self.root), LEAN_NUM_THREADS="1")
        return subprocess.run(["lean", *args], cwd=self.root, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")

    def check_module(self, source, diagnostic=None):
        (self.root / "OwfCommit.lean").write_text(source + "\n", encoding="utf-8")
        built = self.lean("-o", "OwfCommit.olean", "OwfCommit.lean")
        self.assertEqual(built.returncode, 0, built.stdout)
        checked = self.lean("checks/Dependencies.lean")
        if diagnostic is None:
            self.assertEqual(checked.returncode, 0, checked.stdout)
            self.assertIn("distinct declarations in 1 project modules", checked.stdout)
        else:
            self.assertNotEqual(checked.returncode, 0, checked.stdout)
            self.assertIn(diagnostic, checked.stdout)

    def test_valid(self):
        self.check_module("private theorem valid : True := True.intro")

    def test_private_gap(self):
        self.check_module("private theorem incomplete : True := by sorry", "Forbidden axiom")

    def test_project_axiom(self):
        self.check_module("axiom unproved : True", "Project axiom")

    def test_transitive_axiom(self):
        (self.root / "foreign").mkdir()
        (self.root / "foreign/Extra.lean").write_text(
            "axiom notProved : True\ntheorem relay : True := notProved\n", encoding="utf-8")
        built = self.lean("-o", "foreign/Extra.olean", "foreign/Extra.lean")
        self.assertEqual(built.returncode, 0, built.stdout)
        self.check_module("import foreign.Extra\ntheorem outer : True := relay", "Forbidden axiom")

    def test_omitted_module(self):
        (self.root / "Omitted.lean").touch()
        self.check_module("theorem present : True := True.intro", "local modules missing")

    def test_unsafe(self):
        self.check_module("unsafe def untrusted : Nat := 0", "Unsafe declaration")


if __name__ == "__main__":
    unittest.main()
