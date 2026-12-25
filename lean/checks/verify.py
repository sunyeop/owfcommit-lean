"""Build the proof library and check its statements and kernel dependencies.

Run with Python 3.11+ from any directory. Python is optional for the Lean proofs.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "checks"
LOGS = ROOT / ".lake" / "verification"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINTS = {
    "OwfCommit.V19Theorems.main",
    "OwfCommit.V19Theorems.commitment",
    "OwfCommit.V19String.empty_gap",
    "OwfCommit.V19String.padding_bounds",
    "OwfCommit.V19Theorems.argument",
    "OwfCommit.V19Theorems.polynomial_strings",
    "OwfCommit.V19String.polynomial_length",
    "OwfCommit.V19Theorems.both",
    "OwfCommit.V19Theorems.strings",
    "OwfCommit.V19Theorems.readouts",
    "OwfCommit.V19Retained.record_entry",
    "OwfCommit.V19Retained.classical_distance",
    "OwfCommit.V19Retained.discard_record",
    "OwfCommit.V19String.reduction",
    "OwfCommit.V19String.compile",
    "OwfCommit.V19Theorems.of_evaluator",
    "OwfCommit.V19Theorems.existence_iff",
    "OwfCommit.V19MachineNP.equivalent",
}
ENTRY = re.compile(
    r"^'([^\r\n]+)' (?:depends on axioms:\s*\[([^\[\]]+)\]|does not depend on any axioms)[ \t]*$",
    re.MULTILINE,
)


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8-sig")


def source_manifest(root: Path = ROOT) -> tuple[int, str]:
    """Check the explicit Lake roots and hash all build inputs and Lean checks."""
    config = tomllib.loads(read(root / "lakefile.toml"))
    roots = next(lib for lib in config["lean_lib"] if lib["name"] == "OwfCommit")["roots"]
    actual = {p.stem for p in root.glob("*.lean")}
    require(len(roots) == len(set(roots)), "Duplicate Lake root")
    diff = set(roots) ^ actual
    require(not diff, f"Mismatch between sources and Lake roots {sorted(diff)}")
    require("OwfCommit" in actual and "V19Theorems" in actual, "Missing entry point")
    paths = list(root.glob("*.lean")) + list((root / "checks").glob("*.lean"))
    paths += [root / f for f in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")]
    digest = hashlib.sha256()
    for p in sorted(paths, key=lambda path: path.relative_to(root).as_posix()):
        name = p.relative_to(root).as_posix().encode()
        digest.update(name + b"\0" + hashlib.sha256(p.read_bytes()).digest())
    return len(actual), digest.hexdigest()


def parse_axioms(log: str, source: str) -> dict:
    """Check the exact set of requested names, including identifiers ending in '."""
    requests = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    expected = set(requests)
    require(len(expected) == len(requests), "Duplicate request in Axioms.lean")
    require(ENDPOINTS <= expected, "Missing a final theorem in Axioms.lean")
    reports = ENTRY.findall(log)
    remainder = ENTRY.sub("", log).strip()
    require(not remainder, f"Unexpected output in the axiom reports {remainder[:180]!r}")
    seen = Counter(name for name, _ in reports)
    missing = expected - set(seen)
    extra = set(seen) - expected
    repeats = [name for name, n in seen.items() if n != 1]
    require(not (missing or extra or repeats),
            f"Incomplete reports. Missing {sorted(missing)[:5]}, "
            f"extra {sorted(extra)[:5]}, repeated {repeats[:5]}")
    counts: Counter[str] = Counter()
    endpoints = {}
    for name, raw in reports:
        items = [item.strip() for item in raw.split(",")] if raw else []
        used = set(items)
        require(all(items) and len(used) == len(items), f"Malformed axiom list for {name}")
        require(used <= STANDARD, f"Unexpected axioms in {name} {sorted(used - STANDARD)}")
        counts.update(used)
        if name in ENDPOINTS:
            endpoints[name] = sorted(used)
    return {"reports": len(reports), "axiom_counts": dict(counts), "endpoints": endpoints}


def parse_dependencies(log: str, modules: int) -> dict:
    fields = [
        "declarations", "modules", "entries", "private_entries", "structure_entries",
        "compiler_copies", "visited_constants",
    ]
    match = re.fullmatch(
        r"Verified (\d+) distinct declarations in (\d+) project modules\. "
        r"Scanned (\d+) entries, including (\d+) private and (\d+) structure entries\. "
        r"Checked (\d+) compiler copies separately\. Visited (\d+) distinct constants\. "
        r"Axioms \[([^\[\]]+)\]\.",
        " ".join(log.split()),
    )
    require(match is not None, "Missing summary from the kernel dependency audit")
    result = dict(zip(fields, map(int, match.groups()[:-1])))
    used = [item.strip() for item in match.groups()[-1].split(",")]
    require(set(used) <= STANDARD and len(used) == len(set(used)),
            f"Invalid dependency report axioms {used}")
    require(0 < result["declarations"] <= result["entries"] and
            all(result[n] <= result["entries"]
                for n in ("private_entries", "structure_entries", "compiler_copies")),
            "Inconsistent declaration counts")
    require(result["modules"] == modules, "Dependency audit did not cover the source tree")
    return result


def run(env: dict[str, str], name: str, *command: str) -> str:
    target = LOGS / (name + ".log")
    print(f"Running {' '.join(command)}", flush=True)
    with target.open("w", encoding="utf-8", newline="\n", buffering=1) as out:
        proc = subprocess.Popen(command, cwd=ROOT, env=env, text=True, encoding="utf-8",
                                errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert proc.stdout is not None
        for number, line in enumerate(proc.stdout, 1):
            out.write(line)
            if name == "build" and number % 50 == 0:
                print(line.strip(), flush=True)
        status = proc.wait()
    log = read(target)
    if status != 0 or re.search(r"(^error:|: error(?:\(|:)|PANIC|sorryAx)", log, re.MULTILINE):
        raise ValueError(f"Check {name} failed (exit {status}). See {target}\n{log[-1100:]}")
    return log


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="Also replay logical declarations and their imports in an empty Lean kernel.")
    parser.add_argument("--jobs", type=int, default=4, help="Lean worker threads (default 4).")
    parser.add_argument("--no-cache", action="store_true",
                        help="Disable Lake's build artifact cache for the build.")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs requires a positive thread count")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["LEAN_NUM_THREADS"] = str(args.jobs)
    LOGS.mkdir(parents=True, exist_ok=True)
    verified = LOGS / "verified.json"
    verified.unlink(missing_ok=True)
    modules, digest = source_manifest()
    version = run(env, "version", "lake", "env", "lean", "--version").strip()
    options = ["--no-cache"] if args.no_cache else []
    build = run(env, "build", "lake", *options, "build")
    require("Build completed successfully" in build, "Missing successful Lake build summary")

    logs = {}
    for task in ("Claims", "Scope", "Axioms", "Dependencies", "AdaptivePath", "AdaptiveOperation", "NP", "Strings"):
        logs[task] = run(env, task, "lake", "env", "lean", f"checks/{task}.lean")
    for theorem in ENDPOINTS:
        require(theorem in logs["Scope"], f"{theorem} was not printed by Scope.lean")
    reports = parse_axioms(logs["Axioms"], read(CHECKS / "Axioms.lean"))
    dependencies = parse_dependencies(logs["Dependencies"], modules)
    if args.replay:
        replay = run(env, "replay", "lake", "env", "leanchecker", "-v", "--fresh", "OwfCommit")
        require("replaying OwfCommit with --fresh" in replay, "Missing replay marker")

    require(source_manifest() == (modules, digest), "Sources changed during verification")
    summary = {
        "lean": version, "proof_input_sha256": digest, "source_modules": modules,
        "checks": list(logs), "named_checks": reports, "dependencies": dependencies,
        "warnings": {name: len(re.findall(r"\bwarning(?:\([^)]+\))?:", log))
                     for name, log in {"build": build, **logs}.items()},
        "lake_cache_disabled": args.no_cache,
        "fresh_kernel_replay": args.replay,
    }
    public = json.dumps(summary, indent=2, ensure_ascii=False)
    temporary = verified.with_suffix(".json.tmp")
    temporary.write_text(public + "\n", encoding="utf-8")
    temporary.replace(verified)
    print(public)
    print(f"Logs written to {LOGS}")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")
    try:
        main()
    except (OSError, ValueError, StopIteration) as exc:
        print(f"Verification failed. {exc}", file=sys.stderr)
        sys.exit(1)
