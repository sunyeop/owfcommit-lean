# Statistically Hiding Commitments from Any Post-Quantum One-Way Function

This Lean 4 development proves **conditional versions** of the commitment
and statistical zero-knowledge results. The protocol uses classical
communication and classical honest parties. Its security statements
distinguish an unbounded quantum receiver from a uniform quantum
polynomial-time sender.

## What the theorems say

* [The commitment theorem](lean/V19InverterValidExecution.lean#L308)
  derives perfect correctness, statistical hiding and collapse-binding
  in the stated execution model.
* [The NP argument](lean/V19CircuitArgument.lean#L293)
  includes statistical simulation with a reference system. Soundness
  concerns a uniform generator that produces a false instance together
  with the prover's state. The first statement bounds the simulator's
  workspace per round.
* [The simulator running time](lean/V19CircuitArgument.lean#L318)
  follows under additional implementation and cost hypotheses. The fields
  of [the conclusion](lean/V19TrafficArgument.lean#L47) distinguish the
  commitment, completeness, security and running-time guarantees.

The formalization assumes the interactive hashing bound of Chevalier, Holin
and Vu, the estimation and state repair bounds of Chiesa, Ma, Spooner and
Zhandry, and a security condition on the target hash family. It also takes
as inputs the graph reduction, efficiency bounds and implementation
guarantees. These include the average success probability of the compiled
inverter, preservation of the opening advantage and the accuracy of the
simulator calls. A complete formal derivation from the one-way function
assumption alone remains open. The [Korean technical notes](lean/README.md)
describe the individual components.

## Reproduce the checks

Use Lean 4.34.0 and the dependency revisions in
[`lake-manifest.json`](lean/lake-manifest.json). From the repository root, run

```sh
cd lean
lake exe cache get
lake build
lake env lean checks/AdaptiveOperation.lean
lake env lean checks/AdaptivePath.lean
lake env lean checks/Axioms.lean
```

The [recorded audit](audit.json) covers 930 modules and the 8,050
declarations named in [the axiom check](lean/checks/Axioms.lean).
The only axioms reported were `propext`, `Classical.choice` and
`Quot.sound`. The audit checks logical dependencies. Hypotheses in
the theorem statements must still be justified for the intended protocol.

To inspect the statements, open a Lean file in the `lean` directory with
the following commands after building.

```lean
import V19CircuitArgument

#check OwfCommit.V19InverterValidExecution.commitment
#check OwfCommit.V19CircuitArgument.argumentFromAverageInversion
#check OwfCommit.V19CircuitArgument.argumentFromAverageAndCalls
#print OwfCommit.V19TrafficArgument.Conclusion
```

The [source manifest](source.sha256) lists SHA-256 digests relative to
the `lean` directory. It covers the source files used for the recorded
checks. OpenAI Codex assisted with the source audit and documentation.
