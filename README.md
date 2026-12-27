# Statistically Hiding Commitments from Any Post-Quantum One-Way Function

**Sunyeop Kim** · [Paper](paper/owf-commitments.pdf) · [LaTeX](paper/main.tex) · [Proof guide](lean/ProofGuide.md) · [한국어 안내](lean/ProofGuide.ko.md) · [원고와 Lean 대조](docs/ProofMap.ko.md)

Can two classical parties commit to a bit using only a one-way function
that resists quantum inversion? We construct a statistically hiding,
collapse-binding protocol and prove its security in Lean 4. The same
commitment gives a classical statistical zero-knowledge argument for
every NP relation.

The [technical overview](paper/sections/overview.tex) explains the main
difficulty. A classical reduction can inspect a trial opening and return
to the sender's saved state. Measuring a quantum opening may disturb
that state. We finish the first phase of every leaf commitment before
the receiver challenges a parent. This order lets us bound the expected
number of candidate hash targets before the key arrives.

## Main theorems

We assume a family of classical functions $f_n$ with two properties.
A deterministic polynomial-time machine computes $f_n$ correctly on
every $n$-bit input. For a uniform $n$-bit string $x$, each uniform
quantum polynomial-time inverter given $1^n$ and $f_n(x)$ has negligible
probability of finding any $n$-bit preimage.

| Lean entry point | What to read |
| --- | --- |
| [`OwfCommit.Theorems.commitments_and_zk`](lean/OwfCommit/Theorems.lean#L119) | Start with a clocked evaluator and one-wayness against finite-control programs. The conclusion constructs one protocol for bits, strings and NP arguments. |
| [`OwfCommit.CircuitTheorems.commitments_and_zk`](lean/OwfCommit/CircuitTheorems.lean#L251) | Start with a uniform circuit one-way function. The [result](lean/OwfCommit/CircuitTheorems.lean#L192) includes circuit implementations, security experiments and time bounds. |
| [`OwfCommit.CircuitConsequences.owf_iff_machine`](lean/OwfCommit/Circuits/OneWayness.lean#L40) | Compare the two assumptions for the same function family and output lengths. |

The models use worst-case polynomial time, classical messages and
[the same finite gates](lean/OwfCommit/Circuits/Gates/FiniteGateSet.lean)
(H, T, X, CNOT, Toffoli and their inverses). A deterministic machine
generates a gate list from the public size in unary. Actual inputs
arrive on wires. The [two-way simulation](lean/OwfCommit/Circuits/Printing/Bridge.lean)
accounts for classical control, intermediate measurements and retained
quantum memory. For the specified experiments it preserves the joint
outputs and the reference system. The proof fixes the gate set and the
interfaces for messages, preparation and readout.

## Security guarantees

* **Bit commitments.** The [honest parties](lean/OwfCommit/Model/FixedExecution.lean)
  run in classical polynomial time and have perfect correctness. Hiding
  holds statistically against unbounded quantum receivers. In the
  binding experiment the challenger verifies the opening before the
  optional measurement of the committed bit. The opening witness stays
  unmeasured.
* **Strings.** Sequential sessions with fresh honest randomness hide
  equal-length strings and give collapse-binding for the joint opening.
  The parties may generate the public length or receive it before the
  interaction. [The external-length theorem](lean/OwfCommit/Circuits/Consequences.lean#L75)
  gives each fixed uniform sender a common negligible bound over all
  candidate lengths within a polynomial bound.
* **NP arguments.** The [witness-preserving reduction](lean/OwfCommit/Arguments/Reduction/NPReduction.lean)
  gives perfect completeness. Fix a prover and an instance generator,
  both running in uniform quantum polynomial time. If the generator
  produces only false instances paired with a possibly correlated
  prover state, the acceptance probability averaged over generation
  and interaction is negligible.
* **Statistical zero knowledge.** One efficient simulator per verifier
  works without a witness. For each polynomial statement-length bound,
  a common negligible trace-distance bound covers all true instances,
  witnesses and joint auxiliary and reference states. The
  [circuit theorem](lean/OwfCommit/Circuits/Printing/View.lean) also
  covers a separate public record, including messages the verifier
  discards. The circuit implements the simulator exactly. The comparison
  with the real execution is statistical.

## Reading and verification

The [Lean directory](lean/README.md) contains a source guide and build
instructions. The [Korean circuit guide](lean/CircuitGuide.ko.md)
explains the direction of each simulation. The [proof map](docs/ProofMap.ko.md)
compares the paper's arguments with the formal proofs, including changes
of parameters and places where Lean proves a specialized lemma directly.

Save the [interactive map](https://raw.githubusercontent.com/sunyeop/owfcommit-lean/main/docs/ProofMap.ko.html)
as `ProofMap.ko.html` and open it in a browser to compare the revised
manuscript with the [lean-v3 sources](https://github.com/sunyeop/owfcommit-lean/tree/lean-v3/lean).
The [offline viewer](docs/map/README.md) includes the cited passages
and the proof dependencies.

With [Lean 4.34.0](lean/lean-toolchain) and Python 3.11 or later, run

```sh
cd lean
lake exe cache get
python checks/verify.py --no-cache --replay
```

The [verification record](verification/README.md) reports the declared
assumptions, dependency traversal, kernel replay and checks on the
published sources. The formal checks apply to the Lean statements
and proofs. The paper is a separate mathematical exposition.

## Building the paper

Install the LNCS class (`llncs.cls`), pdfLaTeX and latexmk. From the
repository root run

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

The bibliography is in the source. The output is `paper/build/main.pdf`.

## Versions and authorship

[lean-v1](https://github.com/sunyeop/owfcommit-lean/tree/lean-v1)
took some intermediate bounds and implementations as hypotheses.
[lean-v2](https://github.com/sunyeop/owfcommit-lean/tree/lean-v2)
derived the main results from evaluation and one-wayness in the fixed
machine model. [lean-v3](https://github.com/sunyeop/owfcommit-lean/tree/lean-v3)
added the uniform circuit comparison, external public lengths and
joint simulation of the public record. The revised manuscript and
proof map use the same Lean sources and verification record.

Sunyeop Kim and OpenAI Codex worked jointly on the technical development.
Codex drafted most of the manuscript. The author reviewed parts of the work.
