"""Check local imports and initializer symbols in Lean 4.34's generated C.

The source reader recognizes the project's one-import-per-line convention.
It checks local imports, including those of the split modules. The generated
symbol patterns are specific to this compiler and package. The test does
not invoke a C compiler or linker.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
import re
import sys
from pathlib import Path

IMPORT = re.compile(rb"^(?:public )?import (OwfCommit(?:\.\w+)*)[ \t]*\r?$", re.M)
INITIALIZER = rb"((?:(?:runtime|meta)_)?initialize_\w+)"
PACKAGE = re.compile(rb"^(?:(?:runtime|meta)_)?initialize_owfcommit_")
EXPORT = re.compile(rb"^LEAN_EXPORT lean_object\* " + INITIALIZER + rb"\(uint8_t builtin\) \{", re.M)
CALL = re.compile(rb"^res = " + INITIALIZER + rb"\(builtin\);", re.M)
DECLARE = re.compile(rb"^lean_object\* " + INITIALIZER + rb"\(uint8_t builtin\);", re.M)


def symbol(module: bytes) -> bytes:
    return b"initialize_owfcommit_" + module.replace(b".", b"_")


def differences(actual, expected) -> dict:
    seen = Counter(actual)
    required = Counter(expected)
    if seen == required:
        return {}
    return {
        "missing": sorted(x.decode() for x in (required - seen).elements()),
        "extra": sorted(x.decode() for x in (seen - required).elements()),
    }


def check_module(name: bytes, source: bytes, code: bytes) -> tuple[int, dict]:
    header = code.split(b"\n", 3)
    if (len(header) != 4 or header[1].rstrip() != b"// Module: " + name or
            not header[2].startswith(b"// Imports:")):
        raise ValueError(f"{name.decode()}: unknown C file layout")
    local = IMPORT.findall(source)
    imports = [m for m in re.findall(rb"\bimport ([\w.]+)", header[2])
               if m == b"OwfCommit" or m.startswith(b"OwfCommit.")]
    own = symbol(name)
    exported = [own]
    declared = [symbol(m) for m in local]
    calls = declared.copy()
    if re.search(rb"^module\r?$", source, re.M):
        # These modules have regular local imports and no local meta imports.
        parts = [b"runtime_" + own, b"meta_" + own]
        runtime = [b"runtime_" + symbol(m) for m in local]
        exported += parts
        declared += runtime
        calls += parts + runtime
    checks = {"imports": differences(imports, local)}
    for kind, pattern, expected in (("exports", EXPORT, exported),
                                    ("calls", CALL, calls),
                                    ("declarations", DECLARE, declared)):
        found = [m for m in pattern.findall(code) if PACKAGE.match(m)]
        checks[kind] = differences(found, expected)
    return len(local), {k: v for k, v in checks.items() if v}


def inspect(root: Path) -> dict:
    paths = [*root.glob("*.lean"), *(root / "OwfCommit").rglob("*.lean")]
    files = {".".join(p.relative_to(root).with_suffix("").parts).encode(): p for p in paths}
    if (b"OwfCommit" not in files or len(files) != len(paths) or
            not all(re.fullmatch(rb"OwfCommit(?:\.[A-Za-z0-9]+)*", s) for s in files)):
        raise ValueError("expected unique project modules under OwfCommit")
    folder = root / ".lake/build/ir"
    issues = {}
    total = 0
    for name, p in sorted(files.items()):
        source = p.read_bytes()
        missing = set(IMPORT.findall(source)) - files.keys()
        if missing:
            raise ValueError(f"{p}: missing local imports {sorted(missing)}")
        code = (folder / p.relative_to(root).with_suffix(".c")).read_bytes()
        count, differences_found = check_module(name, source, code)
        total += count
        if differences_found:
            issues[name.decode()] = differences_found
    return {"modules": len(files), "local_imports": total, "issues": issues}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=Path("."))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        report = inspect(args.root)
        result = json.dumps(report, indent=2) + "\n"
        if args.output:
            with args.output.open("x", encoding="utf-8", newline="\n") as dest:
                dest.write(result)
            print(report["modules"], "modules,", report["local_imports"], "local imports,",
                  len(report["issues"]), "modules with differences")
        else:
            print(result, end="")
        return int(bool(report["issues"]))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    sys.exit(main())
