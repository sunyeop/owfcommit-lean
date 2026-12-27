"""Attach proof-body paths and Lean source excerpts to the offline map.

Names, ranges and references come from a single local Lean build. A
missing route means only that the selected entry points did not produce
one with these rules. Generated names can occur along the way.
"""
from __future__ import annotations

from collections import defaultdict
import json
from pathlib import Path

from paper_paths import References


ROOTS = [
    "Theorems.commitments_and_zk",
    "CircuitTheorems.commitments_and_zk",
    "CircuitTheorems.Result.precomputed_verifier_and_both_readers",
    "CircuitTheorems.Argument.guarded_verifier",
    "CircuitTheorems.Result.finite_verifier",
    "CircuitTheorems.Result.soundness_with_preparation",
    "CircuitConsequences.machine_security_of_circuit_owf",
    "CircuitTheorems.of_machine_one_wayness",
    "CircuitTheorems.of_flagged_printers",
    "CircuitConsequences.owf_iff_flagged_printers",
]


def attach(files: dict, refs: list, lean: Path) -> dict:
    graph = References(lean / ".lake/paper-references.jsonl")
    reports = [graph.from_name(name, body_only=True) for name in ROOTS]
    sources = {}
    modules = {}
    for data in files.values():
        path = Path(data["path"])
        if path.parts[0] == "lean" and path.parts[1] != "checks" and path.suffix == ".lean":
            mod = ".".join(path.with_suffix("").parts[1:])
            modules[mod] = data
            sources[mod] = data["text"].splitlines()
    locations, available = {}, defaultdict(list)
    with (lean / ".lake/paper-ranges.jsonl").open(encoding="utf-8") as stream:
        for row in stream:
            mod, name, theorem, line, col, stop, start, end = json.loads(row)
            if mod not in graph.origins.get(name, ()):
                raise ValueError(f"unknown location for {mod}/{name}")
            if len(graph.origins[name]) != 1 or not (0 < start <= line <= end):
                continue
            locations[name] = (mod, line, col, stop, start, end)
            if mod in modules:
                available[mod].append((line, name, theorem))

    def locate(name):
        if name not in locations:
            return None
        mod, line, col, stop, start, end = locations[name]
        if mod not in sources:
            sources[mod] = (lean / (mod.replace(".", "/") + ".lean")).read_text(encoding="utf-8-sig").splitlines()
        lines = sources[mod]
        if end > len(lines) or not (0 <= col < stop <= len(lines[line-1])):
            raise ValueError(f"invalid declaration range for {name}")
        token = lines[line-1][col:stop]
        plain = lambda s: s.replace("«", "").replace("»", "")
        if not plain(name).endswith("." + plain(token)) and plain(name) != plain(token):
            return None
        return mod, start, end

    nodes, node_id = [], {}
    excerpts = {}

    def include(report, target):
        parent = -1
        for name in report.path(target):
            key = (parent, name)
            if key not in node_id:
                item = [parent, name.removeprefix("OwfCommit.")]
                if loc := locate(name):
                    mod, start, end = loc
                    item.extend(loc)
                    if mod not in modules:
                        excerpts[mod + ":" + str(start) + "-" + str(end)] = (
                            "\n".join(sources[mod][start-1:end])
                        )
                node_id[key] = len(nodes)
                nodes.append(item)
            parent = node_id[key]
        return parent

    for ref in refs:
        path = Path(files[ref["file"]]["path"])
        if path.parts[0] != "lean" or path.parts[1] == "checks" or path.suffix != ".lean":
            continue
        choices = []
        for line, name, theorem in sorted(available[".".join(path.with_suffix("").parts[1:])]):
            _, _, _, _, start, end = locations[name]
            if end < ref["from"] or start > ref["to"] or not locate(name):
                continue
            report = next((p for p in reports if name in p.paths), None)
            if report is not None:
                choices.append([line, theorem, include(report, name)])
        if choices:
            ref["routes"] = choices
    return {"nodes": nodes, "excerpts": excerpts, "roots": ROOTS}
