"""Run with python checks/test_verify.py. These tests do not invoke Lean."""
import tempfile
import unittest
from pathlib import Path

import verify


class Reports(unittest.TestCase):
    names = sorted(verify.ENDPOINTS)
    requests = "".join(f"#print axioms {name}\n" for name in names)
    reports = "".join(f"'{name}' does not depend on any axioms\n" for name in names)
    extra = "#print axioms Example.lemma'\n"
    report = "'Example.lemma'' depends on axioms: [propext,\n Classical.choice, Quot.sound]"

    def test_valid_reports(self):
        result = verify.parse_axioms(self.reports + self.report, self.requests + self.extra)
        self.assertEqual(result["reports"], len(self.names) + 1)
        self.assertEqual(result["axiom_counts"], {"propext": 1, "Classical.choice": 1, "Quot.sound": 1})
        self.assertEqual(set(result["endpoints"]), verify.ENDPOINTS)

    def test_invalid_reports(self):
        cases = {
            "missing": "",
            "duplicate": self.report + "\n" + self.report,
            "truncated": self.report[:-1],
            "empty list": "'Example.lemma'' depends on axioms: []",
            "empty member": self.report.replace("propext,", "propext,,"),
            "repeated axiom": self.report.replace("propext,", "propext, propext,"),
            "trailing text": self.report + " unexpected",
            "failed command": self.report + "\nfailed to print a declaration",
            "unexpected name": self.report + "\n'Other' does not depend on any axioms",
            "nonstandard axiom": self.report.replace("propext", "Example.assumption"),
            "unfinished proof": self.report.replace("Quot.sound", "sorryAx"),
        }
        for case, suffix in cases.items():
            with self.subTest(case=case), self.assertRaises(ValueError):
                verify.parse_axioms(self.reports + suffix, self.requests + self.extra)

    def test_invalid_requests(self):
        with self.assertRaises(ValueError):
            verify.parse_axioms(self.reports, self.requests + self.requests)
        with self.assertRaises(ValueError):
            verify.parse_axioms(self.report, self.extra)

    def test_module_count(self):
        log = ("Verified 20 distinct declarations in 2 project modules.\n"
               "Scanned 21 entries, including 3 private and 2 structure entries. "
               "Checked 1 compiler copies separately. Visited 100 distinct constants. "
               "Axioms [propext, Classical.choice, Quot.sound].")
        self.assertEqual(verify.parse_dependencies(log, 2)["entries"], 21)
        with self.assertRaises(ValueError):
            verify.parse_dependencies(log, 3)
        for invalid in ("", log + log, log.replace("propext", "sorryAx"),
                        log.replace("21 entries", "19 entries")):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                verify.parse_dependencies(invalid, 2)


class Manifest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "checks").mkdir()
        for path in ("OwfCommit.lean", "V19Theorems.lean", "checks/Scope.lean",
                     "lean-toolchain", "lake-manifest.json"):
            (self.root / path).touch()
        self.set_roots(["OwfCommit", "V19Theorems"])

    def set_roots(self, roots):
        config = f'[[lean_lib]]\nname = "OwfCommit"\nroots = {roots!r}\n'
        (self.root / "lakefile.toml").write_text(config, encoding="utf-8")

    def test_invalid_roots(self):
        for roots in (["OwfCommit", "V19Theorems", "OwfCommit"], ["OwfCommit"],
                      ["OwfCommit", "V19Theorems", "Missing"]):
            with self.subTest(roots=roots):
                self.set_roots(roots)
                with self.assertRaises(ValueError):
                    verify.source_manifest(self.root)

    def test_digest_tracks_proofs_and_checks(self):
        files = [self.root / name for name in ("V19Theorems.lean", "checks/Scope.lean")]
        original = b"example : True := True.intro\n"
        for path in files:
            path.write_bytes(original)
        count, digest = verify.source_manifest(self.root)
        self.assertEqual(count, 2)
        for path in files:
            with self.subTest(file=path.name):
                path.write_bytes(b"example : True := by trivial\n")
                self.assertNotEqual(verify.source_manifest(self.root)[1], digest)
                path.write_bytes(original)
                self.assertEqual(verify.source_manifest(self.root), (count, digest))


if __name__ == "__main__":
    unittest.main()
