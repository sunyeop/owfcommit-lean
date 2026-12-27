"""Local regressions for the pinned circuit sources. No downloads are used."""
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import verify_frontier as check


class SourceAudit(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.notices = self.root / "third_party" / "cslib-frontier"
        shutil.copytree(check.SOURCE, self.notices)
        (self.root / "OwfCommit/Frontier").mkdir(parents=True)
        for name in check.FILES:
            shutil.copyfile(check.ROOT / self.module(name).relative_to(self.root), self.module(name))
        patcher = patch.multiple(check, ROOT=self.root, SOURCE=self.notices)
        patcher.start()
        self.addCleanup(patcher.stop)

    def module(self, name):
        return self.root / "OwfCommit/Frontier" / (name + ".lean")

    def test_source_bodies_and_local_line_endings(self):
        original = check.audit()
        self.assertEqual(original["source_bodies"], 5)
        self.assertEqual(original["notices"], ["LICENSE", "NOTICE"])
        for path in self.root.rglob("*"):
            if path.is_file():
                path.write_bytes(path.read_bytes().replace(b"\r\n", b"\n").replace(b"\n", b"\r\n"))
        self.assertEqual(check.audit(), original)

    def test_source_change(self):
        for name in check.FILES:
            path = self.module(name)
            data = path.read_bytes()
            path.write_bytes(data + b"\n-- altered\n")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "body differs"):
                check.audit()
            path.write_bytes(data)

    def test_missing_or_duplicate_banner(self):
        path = self.module("Code")
        source = path.read_text(encoding="utf-8")
        for count in (0, 2):
            path.write_text(source.replace(check.BANNER, check.BANNER * count), encoding="utf-8")
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, "change notice"):
                check.audit()

    def test_metadata_change(self):
        for name in ("source.json", "LICENSE", "NOTICE"):
            path = self.notices / name
            data = path.read_bytes()
            path.write_bytes(data + b"edited")
            with self.subTest(name=name), self.assertRaises(ValueError):
                check.audit()
            path.write_bytes(data)


if __name__ == "__main__":
    unittest.main()
