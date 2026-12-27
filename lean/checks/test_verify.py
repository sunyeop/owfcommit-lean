"""Run with python checks/test_verify.py. These tests do not invoke Lean."""
import hashlib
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
        self.assertEqual(list(result["axiom_counts"]), sorted(verify.STANDARD))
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


class SignatureChecks(unittest.TestCase):
    names = sorted(verify.ENDPOINTS)

    def test_registered_endpoints_in_checked_sources(self):
        requests = verify.read(verify.CHECKS / "Axioms.lean")
        names = verify.requested_declarations(requests)
        self.assertTrue(verify.ENDPOINTS <= names)
        self.assertIn("OwfCommit.Theorems.commitments_and_zk", names)
        self.assertIn("OwfCommit.CircuitTheorems.commitments_and_zk", names)

    def test_exact_signature(self):
        verify.check_scope("".join(f"{name} : True\n" for name in self.names))

    def test_similar_name_and_incidental_reference(self):
        wanted, *others = self.names
        log = "".join(f"{name} : True\n" for name in others)
        for extra in (f"{wanted}_extra : True", f"  {wanted} : True",
                      f"'{wanted}' does not depend on any axioms"):
            with self.subTest(line=extra), self.assertRaisesRegex(ValueError, "Missing signatures"):
                verify.check_scope(log + extra)


class Manifest(unittest.TestCase):
    required = ["OwfCommit", "OwfCommit.Theorems", "OwfCommit.CircuitTheorems"]

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "checks").mkdir()
        (self.root / "OwfCommit").mkdir()
        for path in ("OwfCommit.lean", "OwfCommit/Theorems.lean",
                     "OwfCommit/CircuitTheorems.lean", "checks/Scope.lean",
                     "lean-toolchain", "lake-manifest.json"):
            (self.root / path).touch()
        self.set_roots(self.required)

    def set_roots(self, roots):
        config = f'[[lean_lib]]\nname = "OwfCommit"\nroots = {roots!r}\n'
        (self.root / "lakefile.toml").write_text(config, encoding="utf-8")

    def test_invalid_roots(self):
        for roots in (self.required + ["OwfCommit"], ["OwfCommit"],
                      self.required + ["Missing"], ["OwfCommit", "Theorems"],
                      [42], "OwfCommit"):
            with self.subTest(roots=roots):
                self.set_roots(roots)
                with self.assertRaises(ValueError):
                    verify.source_manifest(self.root)

    def test_missing_or_ambiguous_library(self):
        path = self.root / "lakefile.toml"
        valid = path.read_text(encoding="utf-8")
        for config in ("", valid + valid, '[[lean_lib]]\nname = "OwfCommit"\n'):
            with self.subTest(config=config), self.assertRaises(ValueError):
                path.write_text(config, encoding="utf-8")
                verify.source_manifest(self.root)

    def test_entry_point_required_even_if_roots_match(self):
        (self.root / "OwfCommit/Theorems.lean").unlink()
        self.set_roots(["OwfCommit", "OwfCommit.CircuitTheorems"])
        with self.assertRaisesRegex(ValueError, "Missing entry point"):
            verify.source_manifest(self.root)

    def test_circuit_entry_point_required_even_if_roots_match(self):
        (self.root / "OwfCommit/CircuitTheorems.lean").unlink()
        self.set_roots(["OwfCommit", "OwfCommit.Theorems"])
        with self.assertRaisesRegex(ValueError, "Missing entry point"):
            verify.source_manifest(self.root)

    def test_top_level_sources_need_registration(self):
        (self.root / "Extra.lean").touch()
        with self.assertRaisesRegex(ValueError, "Extra"):
            verify.source_manifest(self.root)
        self.set_roots(self.required + ["Extra"])
        self.assertEqual(verify.source_manifest(self.root)[0], 4)

    def test_dotted_stem_is_not_a_directory(self):
        (self.root / "OwfCommit/Other.Lemma.lean").touch()
        self.set_roots(self.required + ["OwfCommit.Other.Lemma"])
        with self.assertRaisesRegex(ValueError, "Ambiguous module path"):
            verify.source_manifest(self.root)

    def test_nested_names_and_manifest(self):
        for name in ("Left", "Right"):
            directory = self.root / "OwfCommit" / name
            directory.mkdir()
            (directory / "Basic.lean").write_bytes(b"example : True := True.intro\n")
        self.set_roots(self.required + ["OwfCommit.Left.Basic"])
        with self.assertRaisesRegex(ValueError, "OwfCommit.Right.Basic"):
            verify.source_manifest(self.root)
        self.set_roots(self.required + ["OwfCommit.Left.Basic", "OwfCommit.Right.Basic"])
        paths = ["OwfCommit.lean", "OwfCommit/Theorems.lean", "OwfCommit/CircuitTheorems.lean",
                 "OwfCommit/Left/Basic.lean", "OwfCommit/Right/Basic.lean", "checks/Scope.lean", "lakefile.toml",
                 "lake-manifest.json", "lean-toolchain"]
        expected = hashlib.sha256()
        for name in sorted(paths):
            file_hash = hashlib.sha256((self.root / name).read_bytes()).digest()
            expected.update(name.encode("utf-8") + b"\0" + file_hash)
        external = self.root / ".lake" / "packages" / "OwfCommit"
        external.mkdir(parents=True)
        (external / "Basic.lean").touch()
        self.assertEqual(verify.source_manifest(self.root), (5, expected.hexdigest()))

    def test_digest_tracks_proofs_and_checks(self):
        files = [self.root / name for name in ("OwfCommit/Theorems.lean",
                 "OwfCommit/CircuitTheorems.lean", "checks/Scope.lean")]
        original = b"example : True := True.intro\n"
        for path in files:
            path.write_bytes(original)
        count, digest = verify.source_manifest(self.root)
        self.assertEqual(count, 3)
        for path in files:
            with self.subTest(file=path.name):
                path.write_bytes(b"example : True := by trivial\n")
                self.assertNotEqual(verify.source_manifest(self.root)[1], digest)
                path.write_bytes(original)
                self.assertEqual(verify.source_manifest(self.root), (count, digest))


if __name__ == "__main__":
    unittest.main()
