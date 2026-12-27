# Verification of the uniform circuit edition

[Machine theorem](../lean/OwfCommit/Theorems.lean#L119) · [Circuit theorem](../lean/OwfCommit/CircuitTheorems.lean#L251) · [Summary](../audit.json) · [Full record](verified.json)

The theorems assume a family of functions evaluated by one deterministic
polynomial-time machine. Each uniform quantum polynomial-time inverter
must have negligible success on the image of a random input. The [comparison](../lean/OwfCommit/Circuits/OneWayness.lean#L40)
fixes the family, lengths, finite gates, polynomial clocks and classical
message interface.

The audit concerns the Lean statements and proofs. Kernel replay uses
the same Lean version in a fresh environment. Assessing the
choice of model and the mathematical exposition in the paper requires
reading the definitions. The [proof guide](../lean/ProofGuide.md) and
[Korean comparison](../docs/ProofMap.ko.md) provide starting points.

## Results

The [build](logs/build.log) and all 26 registered checks finished with
zero warnings. The [fresh kernel replay](logs/replay.log) completed
successfully. Both main theorems use only `propext`, `Classical.choice`
and `Quot.sound` as foundational axioms. Evaluation and one-wayness
remain explicit mathematical hypotheses.

| Check | Coverage |
| --- | ---: |
| Library modules imported by `OwfCommit` | 3,209 |
| [Signatures checked by name](logs/Scope.log) | 1,113 |
| [Individual axiom queries](logs/Axioms.log) | 24,118 |
| [Distinct project declarations](logs/Dependencies.log) | 104,510 |
| Entries examined across all module tables | 104,940 |
| Private entries | 29,675 |
| Separately checked compiler copies | 562 |
| Distinct constants reached, including imports | 167,761 |
| [Python tests](logs/unittest.log), including deliberately failing Lean fixtures | 29 |

The [full record](verified.json) lists the toolchain, checks, axiom
reports for the 1,113 selected signatures and warning counts. The
[summary](../audit.json) gives the entry points, exact proof input
digest and checksums of the source manifest, record and PDF.

The named queries cover declarations selected in [Axioms.lean](../lean/checks/Axioms.lean).
The [dependency check](../lean/checks/Dependencies.lean) starts from every
library module and follows references in types and bodies. Its count
includes declarations with no individual axiom query. Shared constants
are counted once in the traversal. [Scope.lean](../lean/checks/Scope.lean)
prints signatures and [Claims.lean](../lean/checks/Claims.lean) uses the
results at explicit types.

## Per-declaration axiom check

[CheckAxiomClosure.lean](CheckAxiomClosure.lean) reads the kernel entries
reachable from the 24,118 queries. It follows references in types,
definitions, theorems, opaque values, inductive declarations, constructors
and recursor rules. It then follows the edges in reverse from each allowed
axiom. This handles cycles without an imported axiom cache. The
[table](axiom-closure.tsv) gives one name per row, followed by the
axioms reached from that name. The [traversal](logs/CheckAxiomClosure.log)
visited 126,428 constants from the named queries. These are syntactic dependencies. A proof
of the same statement could use fewer axioms.

| Axiom | Queries reaching it in the direct traversal | Queries listing it in `#print axioms` |
| --- | ---: | ---: |
| `Classical.choice` | 21,040 | 21,022 |
| `Quot.sound` | 21,993 | 21,975 |
| `propext` | 22,945 | 22,932 |

All 1,113 designated signatures, including both main theorems, have
identical lists in the two checks. The direct traversal finds additional
dependencies for 20 other declarations. See `differences_from_print`
in the [summary](../audit.json) for their names. Lean 4.34 [temporarily
stores an empty list](https://github.com/leanprover/lean4/blob/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b/src/Lean/Util/CollectAxioms.lean#L43-L72)
when visiting a declaration and [shares the cache when exporting a module](https://github.com/leanprover/lean4/blob/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b/src/Lean/Util/CollectAxioms.lean#L133-L142).
A cycle between an inductive type and a constructor can therefore give
an incomplete stored list. For individual declarations, use the direct
traversal. The full library audit also reads kernel entries directly.

A [standalone example](AxiomOrder.lean) holds a type, its constructor
and their environment fixed. Visit the type first and Lean lists
`Classical.choice` for both. Visit the constructor first and Lean stores
an empty list for the type. To see both runs with the pinned toolchain,
execute `lake env lean ../verification/AxiomOrder.lean` from `lean/`.

## Reproduction of the local build

We checked the project in two separate directories on the same Windows
machine. The first used existing pinned dependencies. The second started
from an export of the files in `lean/`, with no project build products.
Each of its nine dependencies had a separate checkout at the recorded
revision. The second run used the standard dependency cache and no
local package overrides.

The two builds produced identical verification reports and identical
per-declaration axiom tables. The first used five Lean worker threads and
the second used four. The logs here come from the second build.

* **Files.** In each build the [Lake input and output hashes](logs/CheckBuild.log)
  matched 3,209 source modules and 9,651 artifacts. The [initializer check](initializers.json)
  matched 6,887 local imports. The [byte comparison](build-comparison.json)
  found 9,649 identical artifacts. The two differing objects were
  `OwfCommit.Arguments.Provers.UniformCosts` and
  `OwfCommit.Circuits.Turing.TMReverseSteps`. Their output hashes also
  changed the import hashes in the build traces of 1,959 downstream
  modules. Those modules had identical output files. Of the changed input
  keys, 3 refer directly to the changed objects and 4,032 record transitive
  imports.
* **Declarations.** The [declaration comparison](declaration-comparison.json)
  read all 3,209 modules, including the six split modules. All proof,
  definition and opaque bodies and recursor rules matched. Four generated
  equation lemmas differed in macro scopes on binder names in their types.
  Erasing those scopes from the affected names left matching names.
  The count of 105,390 entries here includes separately serialized parts.
  The earlier count of 104,940 comes from the imported module tables.
* **Proof map.** The [two Lean extracts](../docs/map/README.md) matched
  byte for byte across builds, with 104,940 declaration reference rows and
  39,931 source ranges. Running the [route checker](../docs/map/check_routes.py)
  against each export gave the same report for the offline map.

## Check a downloaded copy

Use Python 3.11 or later from the repository root.

```sh
python verification/check_record.py
```

This reads the [SHA-256 manifest](../source.sha256), compares every
listed file in `lean/` with its recorded bytes, checks the PDF, proof map and
verification report digests, and compares the stored logs and reports.
It also rebuilds the import graph from the sources and checks the affected
modules and changed import keys in the build comparison. It can run before
installing Lean. The manifest covers the Lean files, guides,
configuration, Python checks and third-party notices.

The proof input digest covers the library and check `.lean` files,
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. In order by
relative path with forward slashes, hash the UTF-8 path, a zero byte and
the 32-byte SHA-256 of the file into one SHA-256 computation. A separate
[check](../lean/checks/verify_frontier.py) verifies the five adapted
CSLib sources and the [license and notices](../lean/third_party/cslib-frontier/README.md).

## Rebuild and replay

Start from a fresh checkout. The project uses [Lean 4.34.0](../lean/lean-toolchain)
and the revisions in the [Lake manifest](../lean/lake-manifest.json).
Use `python3` or `py -3.11` in place of `python` where appropriate.

```sh
cd lean
lake exe cache get
python -m unittest discover -s checks -p "test_*.py"
python checks/verify.py --no-cache --replay --jobs 4
```

The first command after changing directory fetches compiled dependencies.
The `--no-cache` option disables the Lake artifact cache during the build.
Lake can still reuse local outputs in `.lake/build/`, so use a separate
checkout to repeat a full build. The [driver](../lean/checks/verify.py)
runs every registered Lean check and then invokes
`lake env leanchecker -v --fresh OwfCommit`. It checks the proof input
digest at the beginning and end of the run and writes
`.lake/verification/verified.json` only on success.

To recompute the per-declaration table, continue in `lean/` and run

```sh
lake env lean -j1 -DwarningAsError=true ../verification/CheckAxiomClosure.lean
python ../verification/check_record.py --compare-closure .lake/axiom-closure.tsv
```

## Compare builds

Run the following in each `lean/` directory after building it. Keep
both directories in their original locations because Lake traces can
contain absolute source paths.

```sh
lake env lean -j1 -DwarningAsError=true --run ../verification/CheckBuild.lean
python ../verification/check_initializers.py
```

[CheckBuild.lean](CheckBuild.lean) recomputes Lake input and output
hashes from disk. [check_initializers.py](check_initializers.py) compares
local imports with the headers and initializer symbols of the generated
C files. It also checks the runtime and meta initializers of split
modules. This last step checks symbol names without compiling or
linking a native executable.

For a pair of independent builds on the same platform, replace
`SECOND` below with the second project's `lean/` directory.
Run from the first `lean/` directory.

```sh
python ../verification/compare_declarations.py . SECOND
python ../verification/compare_builds.py . SECOND
```

[compare_builds.py](compare_builds.py) requires matching inputs by
default. It returns status 1 if it finds a difference in an artifact
or build trace. It compares the dependency hash, inputs, outputs and schema
version. It ignores the log and normalizes the absolute source paths.
If an input differs, `changed_import_keys` lists every changed hash key
under `deps/imports`, or contains `null` if anything else changed as well.
The comparison returned 1 for the two builds reported here.

[compare_declarations.py](compare_declarations.py) runs
[CheckDeclarations.lean](CheckDeclarations.lean) on every local module
in batches. The checker compares imports and declaration data.
For split modules it reads the base, server and private parts. It
allows differences in macro scopes on otherwise matching outer binder
names. It checks the logical bodies, including proofs, independently
of the serialized representation and environment extensions.

Each Python comparison accepts `--output FILE` to save the report to a new file.

The [previous verification record](https://github.com/sunyeop/owfcommit-lean/tree/lean-v2/verification)
remains available with the previous source tree.
