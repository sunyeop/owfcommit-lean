"""Compare all local Lean declarations across two builds with identical source inputs.

Use Python 3.11+ and Lean from the first project. Run CheckBuild.lean in
each project first. Each batch has a fresh process, which bounds memory
use and keeps the command line short on Windows.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

from compare_builds import fingerprint, sources

CHECK = Path(__file__).with_name("CheckDeclarations.lean").resolve()
SUMMARY = re.compile(
    r"Declarations checked (\d+), theorems (\d+), differing binder scopes (\d+)\. "
    r"All bodies and recursor rules match exactly\."
)
SCOPE = re.compile(r"Generated binder scopes differ in (.+) \((\d+)\)")


def compare(first: Path, second: Path) -> dict:
    if first.samefile(second):
        raise ValueError("Choose two different builds")
    inputs = sources(first)
    if inputs != sources(second):
        raise ValueError("The projects have different proof inputs")
    names = sorted(path[:-5] + ".olean" for path in inputs
                   if path.endswith(".lean") and not path.startswith("checks/"))
    if not names:
        raise ValueError("No modules to compare")
    left, right = (root / ".lake/build/lib/lean" for root in (first, second))
    for path in names:
        if (left / path).samefile(right / path):
            raise ValueError(f"Shared object file {path}")

    entries = proofs = scopes = parts = 0
    changes = []
    chunk = 128
    for start in range(0, len(names), chunk):
        batch = names[start:start + chunk]
        command = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--run",
                   str(CHECK), str(left), str(right), *batch]
        proc = subprocess.run(command, cwd=first, encoding="utf-8", stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if proc.returncode:
            raise ValueError(f"Lean comparison failed\n{proc.stdout[-3000:]}")
        checked = []
        module = ""
        split = summaries = 0
        for line in proc.stdout.splitlines():
            if line.startswith("Checking "):
                module = line.removeprefix("Checking ")
                checked.append(module)
            elif line.startswith("Comparing part "):
                split += 1
            elif match := SUMMARY.fullmatch(line):
                summaries += 1
                entries += int(match[1])
                proofs += int(match[2])
                scopes += int(match[3])
            elif match := SCOPE.fullmatch(line):
                changes.append({"file": module, "declaration": match[1], "scopes": int(match[2])})
        if checked != batch or split % 3 or summaries != len(batch) + 2 * (split // 3):
            raise ValueError(f"Incomplete comparison starting at {batch[0]}")
        parts += summaries
    if sum(item["scopes"] for item in changes) != scopes:
        raise ValueError("Inconsistent count of binder scopes")
    return {
        "proof_input_sha256": fingerprint(inputs),
        "modules": len(names),
        "object_parts": parts,
        "serialized_entries": entries,
        "theorem_entries": proofs,
        "different_binder_scopes": scopes,
        "scope_changes": changes,
        "bodies_and_recursor_rules_match": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        report = compare(args.first.resolve(), args.second.resolve())
        text = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
        if args.output:
            with args.output.open("x", encoding="utf-8", newline="\n") as stream:
                stream.write(text)
            print("Compared", report["modules"], "modules and",
                  report["serialized_entries"], "serialized declaration entries.")
        else:
            print(text, end="")
    except (OSError, KeyError, ValueError) as exc:
        parser.error(str(exc))
    return 0


if __name__ == "__main__":
    sys.exit(main())
