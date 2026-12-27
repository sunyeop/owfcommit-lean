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

    def compile_module(self, name, source):
        path = Path(*name.split("."))
        (self.root / path.parent).mkdir(parents=True, exist_ok=True)
        (self.root / path.with_suffix(".lean")).write_text(source + "\n", encoding="utf-8")
        built = self.lean("-o", str(path.with_suffix(".olean")), str(path.with_suffix(".lean")))
        self.assertEqual(built.returncode, 0, built.stdout)

    def check_module(self, source, diagnostic=None, modules=1):
        self.compile_module("OwfCommit", source)
        checked = self.lean("checks/Dependencies.lean")
        if diagnostic is None:
            self.assertEqual(checked.returncode, 0, checked.stdout)
            self.assertIn(f"distinct declarations in {modules} project modules", checked.stdout)
        else:
            self.assertNotEqual(checked.returncode, 0, checked.stdout)
            self.assertIn(diagnostic, checked.stdout)

    def test_valid(self):
        self.check_module("private theorem valid : True := True.intro")

    def test_nested_modules_with_the_same_stem(self):
        self.compile_module("OwfCommit.Left.Basic", "private theorem ok : True := True.intro")
        self.compile_module("OwfCommit.Right.Basic", "private theorem ok : True := True.intro")
        self.compile_module("OwfCommit.Theorems",
                            "import OwfCommit.Left.Basic\nimport OwfCommit.Right.Basic")
        self.check_module("import OwfCommit.Theorems\ntheorem valid : True := True.intro", modules=4)

    def test_omitted_nested_module(self):
        path = self.root / "OwfCommit" / "Nested"
        path.mkdir(parents=True)
        (path / "Omitted.lean").touch()
        self.check_module("theorem valid : True := True.intro", "OwfCommit.Nested.Omitted")

    def test_nested_private_gap(self):
        self.compile_module("OwfCommit.Nested.Proof", "private theorem incomplete : True := by sorry")
        self.check_module("import OwfCommit.Nested.Proof\ntheorem ok : True := True.intro",
                          "Forbidden axiom")

    def test_nested_unused_axiom(self):
        self.compile_module("OwfCommit.Nested.Proof", "axiom unused : True")
        self.check_module("import OwfCommit.Nested.Proof\ntheorem ok : True := True.intro",
                          "Project axiom")

    def test_private_gap(self):
        self.check_module("private theorem incomplete : True := by sorry", "Forbidden axiom")

    def test_project_axiom(self):
        self.check_module("axiom unproved : True", "Project axiom")

    def test_transitive_axiom(self):
        self.compile_module("foreign.Extra", "axiom notProved : True\ntheorem relay : True := notProved")
        self.check_module("import foreign.Extra\ntheorem outer : True := relay", "Forbidden axiom")

    def test_omitted_module(self):
        (self.root / "Omitted.lean").touch()
        self.check_module("theorem present : True := True.intro", "local modules missing")

    def test_unsafe(self):
        self.check_module("unsafe def untrusted : Nat := 0", "Unsafe declaration")


if __name__ == "__main__":
    unittest.main()
