"""Small graphs exercising the paper-to-proof reader without importing Lean."""
from pathlib import Path
import json
import tempfile
import unittest

from paper_paths import References


class PathTest(unittest.TestCase):
    def read(self, rows):
        with tempfile.TemporaryDirectory() as root:
            f = Path(root) / "proofs.jsonl"
            f.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
            return References(f)

    def test_types(self):
        g = self.read([
            ("A", "OwfCommit.main", True, ["P", "B"], ["B"]),
            ("B", "B", False, [], ["OwfCommit.main"]),
            ("C", "P", False, [], []),
        ])
        r = g.from_name("main")
        self.assertEqual(r.describe("P"), "main ⇢ P")
        self.assertEqual(r.describe("B"), "main → B")
        self.assertEqual(r.summary()["theorems"], 1)
        self.assertNotIn("P", g.from_name("main", body_only=True).paths)

    def test_copies(self):
        rows = [
            ("A", "main", True, [], ["generated"]),
            ("X", "generated", True, ["K"], ["B", "X.local"]),
            ("Y", "generated", True, ["K", "Y.local"], ["B"]),
            ("X", "X.local", True, [], []),
            ("Y", "Y.local", True, [], []),
            ("I", "K", False, [], []),
            ("B", "B", True, [], []),
        ]
        a = self.read(rows).from_name("main")
        b = self.read(reversed(rows)).from_name("main")
        self.assertEqual(set(a.paths), {"main", "generated", "K", "B"})
        self.assertEqual(a.paths, b.paths)
        self.assertEqual(a.modules, b.modules)
        self.assertEqual(set(a.modules), {"A", "B", "I"})
        self.assertEqual(a.summary(), dict(names=4, theorems=3, shared_names=1,
                                           differing_copies=1, modules=3))
        self.assertEqual(a.describe("B"), "main → generated → B")

    def test_different_edge_kinds(self):
        r = self.read([
            ("A", "root", True, [], ["leaf"]),
            ("B", "root", True, ["leaf"], []),
            ("L", "leaf", False, [], []),
        ]).from_name("root")
        self.assertNotIn("leaf", r.paths)
        self.assertFalse(r.modules)

    def test_duplicate_row(self):
        with self.assertRaisesRegex(ValueError, "Duplicate entry"):
            self.read([("A", "x", True, [], [])] * 2)

    def test_inconsistent(self):
        with self.assertRaisesRegex(ValueError, "declaration kind"):
            self.read([("A", "x", True, [], []), ("B", "x", False, [], [])])

    def test_missing(self):
        with self.assertRaisesRegex(ValueError, "Missing local name"):
            self.read([("A", "x", True, ["missing"], [])])


if __name__ == "__main__":
    unittest.main()
