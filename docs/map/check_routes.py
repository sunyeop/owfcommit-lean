"""Verify every displayed route and embedded source excerpt against a Lean export.

Run from lean/ after rendering the offline map. This checks individual
references, not the interpretation of the mathematics in the manuscript.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from bs4 import BeautifulSoup

from map_routes import ROOTS
from paper_paths import References


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent.parent
SOURCE = HERE.parent / "ProofMap.ko.md"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read(path):
    return path.read_text(encoding="utf-8-sig")


def check(page: Path, source: Path, lean: Path) -> dict:
    body = BeautifulSoup(read(page), "html.parser")
    expected = sha256(read(source).encode()).hexdigest()
    require(body.find("meta", attrs={"name": "source-sha256"})["content"] == expected,
            "source fingerprint mismatch")
    data = json.loads(body.select_one("#data").string)
    files, refs, trail = data["files"], data["refs"], data["trail"]
    nodes, excerpts = trail["nodes"], trail["excerpts"]
    require(trail["roots"] == ROOTS, "entry point list mismatch")
    for url, item in files.items():
        path = (HERE.parent / url).resolve()
        require(path.is_relative_to(PROJECT) and item["path"] == path.relative_to(PROJECT).as_posix(),
                f"unexpected source {url}")
        if path.is_relative_to(PROJECT / "lean"):
            path = lean / path.relative_to(PROJECT / "lean")
        require(item["text"] == read(path), f"embedded source changed for {url}")
    graph = References(lean / ".lake/paper-references.jsonl")
    locs = {}
    with (lean / ".lake/paper-ranges.jsonl").open(encoding="utf-8") as ranges:
        for row in ranges:
            mod, name, thm, line, col, stop, start, end = json.loads(row)
            if graph.origins.get(name) == {mod}:
                locs[name] = mod, line, start, end
    full = lambda name: name if name in graph.origins else "OwfCommit." + name
    doc = {}
    public = {}
    for item in files.values():
        p = Path(item["path"])
        if p.parts[0] == "lean" and p.parts[1] != "checks" and p.suffix == ".lean":
            public[".".join(p.with_suffix("").parts[1:])] = item["text"].splitlines()
    roots, depths, used, backed = [], [], set(), 0
    relevant = set()
    for idx, (parent, name, *lines) in enumerate(nodes):
        require(-1 <= parent < idx, f"bad parent for {name}")
        if parent == -1:
            require(name in ROOTS, f"bad root {name}")
            roots.append(name)
            depths.append(1)
        else:
            prior = full(nodes[parent][1])
            require(full(name) in graph.body[prior], f"no body reference {prior} to {name}")
            roots.append(roots[parent])
            depths.append(depths[parent] + 1)
        if not lines:
            continue
        mod, start, end = lines
        m, pos, first, last = locs[full(name)]
        require((mod, start, end) == (m, first, last), f"wrong location for {name}")
        if mod not in doc:
            doc[mod] = read(lean / (mod.replace(".", "/") + ".lean")).splitlines()
        require(1 <= start <= pos <= end <= len(doc[mod]), f"bad lines for {name}")
        if mod not in public:
            key = f"{mod}:{start}-{end}"
            require(excerpts[key] == "\n".join(doc[mod][start-1:end]), f"changed excerpt {key}")
            used.add(key)
        backed += 1
    require(used == excerpts.keys(), "unreferenced excerpt")
    anchors = body.select("article a[data-ref]")
    require(len(anchors) == len(refs), "reference count mismatch")
    choices, linked = set(), 0
    selected = Counter()
    for i, ref in enumerate(refs):
        link = anchors[i]
        require(int(link["data-ref"]) == i and link["href"].split("#")[0] == ref["file"],
                f"bad source link {i}")
        entry = files[ref["file"]]
        require(1 <= ref["from"] <= ref["to"] <= len(entry["text"].splitlines()),
                f"out of bounds {i}")
        if ref.get("routes"):
            linked += 1
        for line, theorem, idx in ref.get("routes", []):
            name = full(nodes[idx][1])
            mod, pos, first, last = locs[name]
            require(entry["path"] == f"lean/{mod.replace('.', '/')}.lean" and pos == line and
                    first <= ref["to"] and last >= ref["from"], f"wrong anchor for {name}")
            require(theorem == (name in graph.theorem), f"wrong declaration kind for {name}")
            choices.add(name)
            selected[roots[idx]] += 1
            while idx >= 0 and idx not in relevant:
                relevant.add(idx)
                idx = nodes[idx][0]
    require(len(relevant) == len(nodes), "unreachable nodes")
    return {
        "source_sha256": expected, "html_sha256": sha256(page.read_bytes()).hexdigest(),
        "embedded_files": len(files), "references": len(refs), "references_with_paths": linked,
        "distinct_targets": len(choices), "theorem_targets": len(graph.theorem.intersection(choices)),
        "nodes": len(nodes), "locations": backed, "maximum_path_nodes": max(depths),
        "options_by_root": dict(sorted(selected.items())), "extra_excerpts": len(excerpts),
        "body_edges": sum(n[0] >= 0 for n in nodes),
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", type=Path, default=Path.cwd())
    cli.add_argument("--source", type=Path, default=SOURCE)
    cli.add_argument("--html", type=Path, default=SOURCE.with_suffix(".html"))
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    data = check(args.html, args.source, args.lean)
    report = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        with args.output.open("x", encoding="utf-8", newline="\n") as out:
            out.write(report)
    print(report, end="")


if __name__ == "__main__":
    main()
