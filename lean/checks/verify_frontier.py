"""Check the five Frontier source bodies offline against their pinned hashes."""
from __future__ import annotations

from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "third_party" / "cslib-frontier"
REVISION = "f76230fd861a20f6bdb605224b951319bd4d8d9a"
INDEX = "4e9f61aadb6d76f63c80671e7a9694a0773bd354fd23c584f7fa126adca0a2f3"
BANNER = "-- Local change for owfcommit: imports use the OwfCommit.Frontier modules and the Lean 4.34 compatibility file.\n"
FILES = {"Hadamard", "Measurement", "Qubits", "Basic", "Code"}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def audit() -> dict:
    data = (SOURCE / "source.json").read_bytes().replace(b"\r\n", b"\n")
    if digest(data) != INDEX:
        raise ValueError("Unexpected Frontier source index")
    index = json.loads(data)
    if index["revision"] != REVISION:
        raise ValueError("Unexpected Frontier revision")
    files = index["sources"]
    if len(files) != len(FILES) or {Path(p).stem for p in files} != FILES:
        raise ValueError("Unexpected set of vendored modules")
    names = {"OwfCommit.Frontier.Compatibility": "CslibFrontier.Init"}
    for path, item in files.items():
        expected = "OwfCommit.Frontier." + Path(path).stem
        if item["local"] != expected.replace(".", "/") + ".lean":
            raise ValueError(f"Bad module mapping for {path}")
        names[expected] = path.removesuffix(".lean").replace("/", ".")
    for path, item in files.items():
        code = (ROOT / item["local"]).read_text(encoding="utf-8")
        if code.count(BANNER) != 1:
            raise ValueError(f"Missing or duplicate local change notice in {path}")
        code = code.replace(BANNER, "")
        for local, upstream in names.items():
            code = code.replace(f"public import {local}\n", f"public import {upstream}\n")
        if digest(code.encode("utf-8")) != item["sha256"]:
            raise ValueError(f"Frontier source body differs in {path}")
    for name, expected in index["notices"].items():
        if name not in {"LICENSE", "NOTICE"} or digest((SOURCE / name).read_bytes().replace(
                b"\r\n", b"\n")) != expected:
            raise ValueError(f"Frontier notice differs in {name}")
    if set(index["notices"]) != {"LICENSE", "NOTICE"}:
        raise ValueError("Missing Frontier license or notice")
    return {"revision": REVISION, "index_sha256": INDEX,
            "source_bodies": len(files), "notices": sorted(index["notices"])}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
