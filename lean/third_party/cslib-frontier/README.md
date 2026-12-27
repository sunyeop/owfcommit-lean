# CSLib Frontier quantum circuit sources

The five modules listed in [source.json](source.json) come from
[CSLib Frontier at f76230fd](https://github.com/cslib-community/cslib-frontier/tree/f76230fd861a20f6bdb605224b951319bd4d8d9a/CslibFrontier).
They retain their original copyright headers. The upstream [LICENSE](LICENSE)
and [NOTICE](NOTICE) accompany this subset. The full upstream notice
includes components outside this subset.

Each module has a short local change notice. Its public imports use the
local `OwfCommit.Frontier` module names. The definitions and proofs of the
five source modules are unchanged. [verify_frontier.py](../../checks/verify_frontier.py)
undoes the import renaming and removes the change notice in memory, then
compares the resulting UTF-8 source to the pinned SHA-256 digests. This
check uses local files only.

[`OwfCommit.Frontier.Compatibility`](../../OwfCommit/Frontier/Compatibility.lean) is a local
compatibility module. It imports the Mathlib tactics used by the five
modules and proves the matrix reindexing fact on Mathlib v4.34.0.
It replaces the upstream project initialization import, which uses
CSLib lint and tactic setup. The original revision targets
[Lean v4.38.0-rc2](https://github.com/cslib-community/cslib-frontier/blob/f76230fd861a20f6bdb605224b951319bd4d8d9a/lean-toolchain).

The bridge uses the actual `Cslib.Quantum.GateCode`, `PlacedGate`,
`Circuit.ofCodes`, `Circuit.matrix` and `Circuit.measure` declarations.
The source subset covers H, NOT, CNOT and Toffoli. The upstream uniform
machine, BQP, deferred-measurement, and UC libraries have separate
dependencies and are outside this import. The uniform generators in the
circuit proofs are defined and proved locally.
