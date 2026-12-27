"""Follow references from a project theorem after running PaperReferences.lean.

The default search includes type edges. A missing path never rules out a
comparable argument elsewhere. For duplicated generated names the search
uses only edges of the same kind present in every copy. Their names count
once, but they cannot by themselves establish a module of origin.
"""
import argparse
import collections
import json
from pathlib import Path
import sys


class References:
    def __init__(self, raw=Path(".lake/paper-references.jsonl")):
        self.origins = collections.defaultdict(set)
        self.theorem = set()
        self.ty = {}
        self.body = {}
        self.different = set()
        with raw.open(encoding="utf-8") as inp:
            for line in inp:
                mod, name, proof, ty, body = json.loads(line)
                origins = self.origins[name]
                if mod in origins:
                    raise ValueError(f"Duplicate entry for {name} within {mod}")
                if not origins:
                    self.ty[name], self.body[name] = set(ty), set(body)
                    if proof:
                        self.theorem.add(name)
                else:
                    if proof != (name in self.theorem):
                        raise ValueError(f"Inconsistent declaration kind for {name}")
                    if self.ty[name] != set(ty) or self.body[name] != set(body):
                        self.different.add(name)
                    self.ty[name].intersection_update(ty)
                    self.body[name].intersection_update(body)
                origins.add(mod)
        for name in self.origins:
            for refs in (self.ty[name], self.body[name]):
                for ref in refs:
                    if ref not in self.origins:
                        raise ValueError(f"Missing local name {ref} referenced by {name}")

    def from_name(self, entry, *, body_only=False):
        root = entry if entry in self.origins else "OwfCommit." + entry
        if root not in self.origins:
            raise KeyError(root)
        paths = {root: None}
        edges = {}
        queue = collections.deque([root])
        while queue:
            current = queue.popleft()
            outgoing = [("body", self.body[current])]
            if not body_only:
                outgoing.append(("type", self.ty[current]))
            for label, targets in outgoing:
                for ref in sorted(targets):
                    if ref in paths:
                        continue
                    paths[ref] = current
                    edges[ref] = label
                    queue.append(ref)
        return Report(self, paths, edges)


class Report:
    def __init__(self, graph, paths, edges):
        self.graph = graph
        self.paths = paths
        self.edges = edges
        self.modules = collections.defaultdict(set)
        self.shared = set()
        for name in paths:
            origins = graph.origins[name]
            if len(origins) == 1:
                self.modules[next(iter(origins))].add(name)
            else:
                self.shared.add(name)

    def named(self, query):
        return [name for name in self.paths if name.endswith("." + query) or name == query]

    def path(self, name):
        result = []
        while name:
            result.append(name)
            name = self.paths[name]
        return list(reversed(result))

    def describe(self, name):
        marks = {"type": " ⇢ ", "body": " → "}
        return "".join(
            marks.get(self.edges.get(node), "") + node.removeprefix("OwfCommit.")
            for node in self.path(name)
        )

    def summary(self):
        return dict(
            names=len(self.paths),
            modules=len(self.modules),
            shared_names=len(self.shared),
            differing_copies=len(self.graph.different.intersection(self.shared)),
            theorems=sum(x in self.graph.theorem for x in self.paths),
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path(".lake/paper-references.jsonl"))
    parser.add_argument("--root", default="Theorems.commitments_and_zk", help="full name, OwfCommit prefix optional")
    parser.add_argument("--body-only", action="store_true", help="omit references in types")
    parser.add_argument("targets", nargs="*", help="declaration names or unique suffixes")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    try:
        graph = References(args.input)
        report = graph.from_name(args.root, body_only=args.body_only)
    except (OSError, KeyError, ValueError) as err:
        parser.error(str(err))
    print(args.root, json.dumps(report.summary(), sort_keys=True))
    failed = False
    for query in args.targets:
        matches = report.named(query)
        if query in matches:
            matches = [query]
        elif "OwfCommit." + query in matches:
            matches = ["OwfCommit." + query]
        if len(matches) != 1:
            failed = True
            msg = "ambiguous" if matches else "no path"
            print(f"{query} ({msg})", *sorted(matches), file=sys.stderr)
            continue
        print(report.describe(matches[0]))
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
