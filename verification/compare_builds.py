"""Compare two builds without trusting Lake's saved file hashes.

Run after CheckBuild.lean in both directories. By default this requires
identical proof inputs and compares every project module. The optional
--overlap mode compares only the modules with matching source bytes and
lists all exclusions. A difference in a build artifact is reported even
if it has no effect on the logical declarations.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path


def digest(file: Path) -> bytes:
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").digest()


def sources(root: Path) -> dict[str, bytes]:
    names = [*root.glob("*.lean"), *(root / "OwfCommit").rglob("*.lean"),
             *(root / "checks").rglob("*.lean")]
    names.extend(root / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"))
    if not (root / "OwfCommit.lean").is_file():
        raise ValueError(f"missing OwfCommit.lean under {root}")
    return {p.relative_to(root).as_posix(): digest(p) for p in names}


def fingerprint(hashes: dict[str, bytes]) -> str:
    result = hashlib.sha256()
    for key, value in sorted(hashes.items()):
        result.update(key.encode() + b"\0" + value)
    return result.hexdigest()


def trace(root: Path, stem: str) -> dict:
    path = root / ".lake/build/lib/lean" / (stem + ".trace")
    data = json.loads(path.read_text(encoding="utf-8-sig"))
    if data["synthetic"]:
        raise ValueError(f"synthetic trace at {path}")
    source = root / (stem + ".lean")
    found = 0
    for row in data["inputs"]:
        if row[0].endswith(".lean") and (root / row[0]).resolve() == source.resolve():
            row[0] = source.relative_to(root).as_posix()
            found += 1
    if found != 1:
        raise ValueError(f"{found} matching source paths in {path}")
    return data


def changed_import_keys(left: list, right: list) -> list[str] | None:
    """List changed import hashes, or return None for any other input change."""
    keys = []

    def compare_rows(a, b, path: tuple[str, ...]) -> bool:
        if a == b:
            return True
        if isinstance(a, str) and isinstance(b, str):
            if (len(path) != 3 or path[:2] != ("deps", "imports") or
                    not re.fullmatch(r"[0-9a-f]{16}", a) or not re.fullmatch(r"[0-9a-f]{16}", b)):
                return False
            keys.append(path[2])
            return True
        if not isinstance(a, list) or not isinstance(b, list) or len(a) != len(b):
            return False
        for (label, x), (other, y) in zip(a, b):
            if label != other or not compare_rows(x, y, (*path, label)):
                return False
        return True

    return keys if compare_rows(left, right, ()) else None


def artifacts(stem: str, split: bool) -> dict[str, Path]:
    lib = Path("lib/lean")
    exts = ["olean", "ilean"]
    if split:
        exts += ["olean.private", "olean.server", "ir", "ir.sig"]
    outputs = {ext: lib / f"{stem}.{ext}" for ext in exts}
    outputs["c"] = Path("ir") / f"{stem}.c"
    return outputs


def compare(first: Path, second: Path, overlap: bool) -> tuple[dict, bool]:
    if first.samefile(second):
        raise ValueError("choose two different build directories")
    roots = (first, second)
    a, b = map(sources, roots)
    common = {k for k in a.keys() & b.keys() if a[k] == b[k]}
    different = sorted((a.keys() | b.keys()) - common)
    if different and not overlap:
        raise ValueError(f"{len(different)} unequal source inputs, first {different[:4]}")
    modules = sorted(k[:-5] for k in common if k.endswith(".lean") and not k.startswith("checks/"))
    if not modules:
        raise ValueError("no shared module sources")
    mismatches, trace_diffs = [], []
    counts: Counter[str] = Counter()
    first_hashes, second_hashes = {}, {}
    for name in modules:
        ta, tb = (trace(root, name) for root in roots)
        changed = [key for key in ("depHash", "inputs", "outputs", "schemaVersion")
                   if ta[key] != tb[key]]
        if changed:
            difference = {"module": name, "fields": changed}
            if "inputs" in changed:
                difference["changed_import_keys"] = changed_import_keys(ta["inputs"], tb["inputs"])
            trace_diffs.append(difference)
        if ta["outputs"]["m"] != tb["outputs"]["m"]:
            raise ValueError(f"module system mismatch for {name}")
        for ext, rel in artifacts(name, ta["outputs"]["m"]).items():
            p, q = (root / ".lake/build" / rel for root in roots)
            if p.samefile(q):
                raise ValueError(f"shared output file for {rel}")
            x, y = digest(p), digest(q)
            counts[ext] += 1
            first_hashes[rel.as_posix()] = x
            second_hashes[rel.as_posix()] = y
            if x != y:
                mismatches.append({"file": rel.as_posix(), "first": x.hex(), "second": y.hex()})
    result = {
        "mode": "overlap" if overlap else "full",
        "proof_input_sha256": [fingerprint(a), fingerprint(b)],
        "unequal_or_unshared_inputs": different,
        "compared_modules": len(modules),
        "compared_artifacts": counts.total(),
        "by_extension": dict(sorted(counts.items())),
        "artifact_set_sha256": [fingerprint(first_hashes), fingerprint(second_hashes)],
        "different_traces": trace_diffs,
        "different_artifacts": mismatches,
    }
    return result, not (trace_diffs or mismatches)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    parser.add_argument("--overlap", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        data, ok = compare(args.first.resolve(), args.second.resolve(), args.overlap)
        text = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
        if args.output:
            with args.output.open("x", encoding="utf-8", newline="\n") as stream:
                stream.write(text)
            print(f"Compared {data['compared_modules']} modules and {data['compared_artifacts']} files")
            print(f"Different traces {len(data['different_traces'])}, files {len(data['different_artifacts'])}")
        else:
            print(text, end="")
        return 0 if ok else 1
    except (OSError, KeyError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    sys.exit(main())
