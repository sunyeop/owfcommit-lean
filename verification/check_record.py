"""Compare the published verification record with a source checkout.

Run with Python 3.11 or later. This checks file integrity and the consistency
of the recorded evidence. For a new Lean run, use lean/checks/verify.py.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
PROJECT = REPO / "lean"
sys.path.insert(0, str(PROJECT / "checks"))

from check_initializers import IMPORT
import verify
import verify_frontier


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def sources(file: Path) -> int:
    expected = set()
    for row in file.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([^\\\r\n]+)", row)
        require(match is not None, f"Malformed manifest row {row!r}")
        checksum, name = match.groups()
        path = (PROJECT / name).resolve()
        require(path.is_relative_to(PROJECT) and name == path.relative_to(PROJECT).as_posix(),
                f"Invalid manifest path {name}")
        require(name not in expected, f"Duplicate manifest path {name}")
        require(digest(path) == checksum, f"Changed file lean/{name}")
        expected.add(name)

    # The build tree and Python caches are outside the source manifest.
    required = {".gitignore", "lakefile.toml", "lake-manifest.json", "lean-toolchain"}
    required.update(p.name for p in PROJECT.glob("*.md"))
    paths = [*verify.module_sources().values(), *(PROJECT / "checks").rglob("*.lean"),
             *(PROJECT / "checks").rglob("*.py"), *(PROJECT / "third_party").rglob("*")]
    required.update(p.relative_to(PROJECT).as_posix() for p in paths if p.is_file())
    require(required == expected, f"Manifest coverage differs at {sorted(expected ^ required)[:4]}")
    return len(expected)


def check_closure(printed: str, record: dict) -> None:
    path = HERE / "axiom-closure.tsv"
    require(record["file"] == "verification/axiom-closure.tsv" and
            digest(path) == record["sha256"], "Axiom closure file hash mismatch")
    roots = verify.requested_declarations(verify.read(verify.CHECKS / "Axioms.lean"))
    direct = {}
    counts = Counter()
    for row in path.read_text(encoding="utf-8").splitlines():
        name, *used = row.split("\t")
        require(name in roots and name not in direct, f"Unexpected closure record for {name}")
        require(sorted(set(used)) == used and set(used) <= verify.STANDARD,
                f"Invalid list of reachable axioms for {name}")
        direct[name] = set(used)
        counts.update(used)
    require(direct.keys() == roots and record["roots"] == len(direct), "Missing closure record")
    require(record["axiom_counts"] == counts, "Direct axiom counts differ")
    differences = set()
    for name, text in verify.ENTRY.findall(printed):
        reported = {v.strip() for v in text.split(",") if v.strip()}
        require(reported <= direct[name], f"Unexplained printed axiom for {name}")
        if reported != direct[name]:
            differences.add(name)
    require(not differences.intersection(verify.ENDPOINTS), "Endpoint axiom lists differ")
    require(sorted(differences) == record["differences_from_print"],
            "Difference between the direct and printed axiom lists changed")


def check_imports(files: dict, decls: dict, comparison: dict) -> None:
    """Check the trace differences in this edition against the source import graph."""
    imports = {name: [m.decode() for m in IMPORT.findall(source.read_bytes())]
               for name, source in verify.module_sources().items()}
    users = defaultdict(set)
    for name, deps in imports.items():
        for dep in deps:
            require(dep in imports, f"Unknown local import {dep}")
            users[dep].add(name)
    require(sum(map(len, imports.values())) == comparison["local_imports"],
            "Local import count differs from source")

    objects = {item["file"] for item in decls["scope_changes"]}
    require({item["file"] for item in files["different_artifacts"]} ==
            {"lib/lean/" + name for name in objects}, "Unexpected object file differences")
    changed = {name.removesuffix(".olean").replace("/", ".") for name in objects}
    require(changed <= imports.keys(), "Unknown module in declaration comparison")
    affected = set(changed)
    pending = list(changed)
    while pending:
        new = users[pending.pop()] - affected
        pending.extend(new)
        affected.update(new)
    downstream = affected - changed
    traces = {row["module"].replace("/", "."): row for row in files["different_traces"]}
    require(len(traces) == len(files["different_traces"]) and traces.keys() == affected and
            len(downstream) == comparison["downstream_traces"], "Trace coverage mismatch")
    for name in changed:
        require(traces[name]["fields"] == ["outputs"], f"Unexpected input change for {name}")
    for name in downstream:
        expected = [dep + ":importAllArts" for dep in imports[name] if dep in changed]
        expected += [dep + " transitive imports (legacy)" for dep in imports[name]
                     if dep in downstream]
        row = traces[name]
        require(row["fields"] == ["depHash", "inputs"] and
                Counter(row["changed_import_keys"]) == Counter(expected),
                f"Import changes do not match the source dependencies of {name}")
    print(f"Matched {len(downstream)} downstream traces to the source imports.")


def check_builds(comparison: dict, fingerprint: str, count: int) -> None:
    for key, name in (("files", "build-comparison.json"),
                      ("declarations", "declaration-comparison.json")):
        require(comparison[key] == "verification/" + name and
                digest(HERE / name) == comparison[key + "_sha256"], f"Changed report {name}")
    files = json.loads((HERE / "build-comparison.json").read_bytes())
    decls = json.loads((HERE / "declaration-comparison.json").read_bytes())
    imports = json.loads((HERE / "initializers.json").read_bytes())
    require(files["mode"] == "full" and not files["unequal_or_unshared_inputs"],
            "Build comparison omitted some proof inputs")
    require(files["proof_input_sha256"] == [fingerprint, fingerprint] and
            decls["proof_input_sha256"] == fingerprint, "Comparison input hash mismatch")
    require(files["compared_modules"] == decls["modules"] == imports["modules"] == count,
            "Comparison coverage mismatch")
    require(not imports["issues"] and imports["local_imports"] == comparison["local_imports"],
            "Initializer record mismatch")
    require(files["compared_artifacts"] == sum(files["by_extension"].values()) and
            len(files["different_artifacts"]) == comparison["different_artifacts"],
            "Build artifact counts differ")
    require(decls["bodies_and_recursor_rules_match"] and
            sum(item["scopes"] for item in decls["scope_changes"]) ==
            decls["different_binder_scopes"] == comparison["different_binder_scopes"],
            "Declaration comparison mismatch")
    check_imports(files, decls, comparison)


def check(recomputed: Path | None = None) -> None:
    index = json.loads((REPO / "audit.json").read_bytes())
    record = HERE / "verified.json"
    manifest = REPO / "source.sha256"
    require(index["record"] == "verification/verified.json" and
            index["record_sha256"] == digest(record), "Verification record hash mismatch")
    require(index["manifest"] == "source.sha256" and index["manifest_base"] == "lean/" and
            index["manifest_sha256"] == digest(manifest), "Source manifest hash mismatch")
    require(index["paper_sha256"] == digest(REPO / "paper" / "owf-commitments.pdf"),
            "Paper hash mismatch")
    require(index["viewer_sha256"] == digest(REPO / "docs" / "ProofMap.ko.html"),
            "Proof map hash mismatch")
    files = sources(manifest)
    result = json.loads(record.read_bytes())
    require(index["toolchain"] == verify.read(PROJECT / "lean-toolchain").strip(),
            "Toolchain pin mismatch")
    packages = json.loads((PROJECT / "lake-manifest.json").read_bytes())["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [index["mathlib"]],
            "Mathlib pin mismatch")
    count, fingerprint = verify.source_manifest()
    require(count == result["source_modules"] == index["modules"], "Module count mismatch")
    require(fingerprint == result["proof_input_sha256"] == index["proof_input_sha256"],
            "Proof input hash mismatch")
    check_builds(index["build_comparison"], fingerprint, count)
    require(verify_frontier.audit() == result["frontier"], "Imported source mismatch")
    require(list(verify.CHECK_NAMES) == result["checks"], "Check list mismatch")
    require(set(verify.CHECK_NAMES) ==
            {p.relative_to(verify.CHECKS).with_suffix("").as_posix()
             for p in verify.CHECKS.rglob("*.lean")}, "Unregistered Lean check")
    require(result["checked_endpoints"] == index["checked_endpoints"] == len(verify.ENDPOINTS),
            "Endpoint count mismatch")
    require(result["warnings"] == dict.fromkeys(["build", *verify.CHECK_NAMES], 0),
            "Missing warning count or nonzero warning count")
    require(result["fresh_kernel_replay"] and result["lake_cache_disabled"],
            "Unexpected build or kernel replay options")

    def log(name: str) -> str:
        return verify.read(HERE / "logs" / f"{name}.log")

    require("Build completed successfully" in log("build"), "Missing build summary")
    require(log("version").strip() == result["lean"], "Lean version mismatch")
    require("replaying OwfCommit with --fresh" in log("replay"), "Missing replay marker")
    verify.check_scope(log("Scope"))
    reports = verify.parse_axioms(log("Axioms"), verify.read(verify.CHECKS / "Axioms.lean"))
    require(reports == result["named_checks"], "Axiom reports disagree")
    check_closure(log("Axioms"), index["axiom_closure"])
    if recomputed is not None:
        require(recomputed.read_text(encoding="utf-8") ==
                (HERE / "axiom-closure.tsv").read_text(encoding="utf-8"),
                "The recomputed axiom closure differs from the published table")
        print("Recomputed axiom closure matches every published row.")
    require(index["named_axiom_checks"] == reports["reports"], "Axiom query count mismatch")
    require(index["axioms_seen"] == sorted(reports["axiom_counts"]), "Axiom list mismatch")
    require({index["entry_point"], index["circuit_entry_point"]} == {
        "OwfCommit.Theorems.commitments_and_zk", "OwfCommit.CircuitTheorems.commitments_and_zk"
    } <= set(index["main_declarations"]), "Missing entry point")
    for name, axioms in index["main_declarations"].items():
        require(reports["endpoints"][name] == axioms, f"Changed assumptions for {name}")
    dependencies = verify.parse_dependencies(log("Dependencies"), count)
    require(result["dependencies"] == dependencies, "Dependency report mismatch")
    require(index["declarations_audited"] == dependencies["declarations"],
            "Declaration count mismatch")
    require(index["visited_constants"] == dependencies["visited_constants"],
            "Dependency count mismatch")
    print(f"Checked {files} files in lean/, {count} library modules and "
          f"{reports['reports']} axiom reports.")
    print(f"Proof input SHA-256  {fingerprint}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-closure", type=Path, metavar="FILE",
                        help="Also compare the output of CheckAxiomClosure.lean.")
    try:
        check(parser.parse_args().compare_closure)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        sys.exit(f"Record check failed. {exc}")
