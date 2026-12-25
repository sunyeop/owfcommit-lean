# Statistically Hiding Commitments from Any Post-Quantum One-Way Function

**Sunyeop Kim** · [Read the paper](paper/owf-commitments.pdf) · [LaTeX source](paper/main.tex) · [Main theorem](lean/V19Theorems.lean#L108) · [한국어 증명 안내](lean/ProofGuide.ko.md)

Can two classical parties commit to a bit using a general one-way function
when the sender or receiver can perform quantum computations? We give a
construction in a uniform model of quantum computation and formalize its
security in Lean 4. The same commitment gives a classical statistical
zero-knowledge argument for every NP relation.

The [technical overview](paper/sections/overview.tex) explains how to record
possible hash targets before the key arrives while preserving the sender's
ability to detect a measurement. The proof bounds the expected size of a
candidate set that the reduction never has to enumerate.

## What Lean proves

[`OwfCommit.V19Theorems.main`](lean/V19Theorems.lean#L108) takes a function
family and a polynomially clocked classical machine. The machine must compute
the family on every input. Every [uniform quantum inverter](lean/V19UniformInverter.lean)
in the model must have negligible probability of finding a preimage of the
image of a uniform input. The existence of such a family is an assumption.

| Result | Guarantee in the formal model |
| --- | --- |
| [Bit commitment](lean/V19FixedExecution.lean) | Classical honest parties, perfect correctness, statistical hiding against unbounded quantum receivers and collapse-binding against uniform senders and distinguishers. The experiment verifies the opening before measuring the bit and leaves its witness unmeasured. |
| [String commitment](lean/V19StringModel.lean) | Sequential executions use independent honest randomness. A uniform polynomial-time program generates the public length. The [binding proof](lean/V19StringSecurity.lean) covers the whole message. |
| [NP argument](lean/V19Main.lean) | Perfect completeness and computational soundness. Acceptance is averaged over the interaction and each [uniform generator](lean/V19SharedOpeningProgram.lean#L392) that always prepares a false instance together with the prover's state. |
| [Statistical zero knowledge](lean/RelationExecution.lean) | For each verifier, one simulator works for every true instance and witness within each polynomial length bound. The comparison includes the verifier's [retained state](lean/V19RetainedOutput.lean) and the untouched reference. No separate transcript of discarded messages is appended. |

The assumptions and conclusions use the repository's [finite control](lean/V19UniformWordMachine.lean)
and [fixed gate set](lean/V19FiniteGateSet.lean). Equivalence with other
definitions of quantum polynomial time is outside the formalization. The
checks concern the Lean statements and proofs. They do not certify every
sentence of the paper or establish the security of a particular function.

## Check the proof

Use [Lean 4.34.0](lean/lean-toolchain), the [pinned dependencies](lean/lake-manifest.json)
and Python 3.11 or newer. From the repository root run

```sh
cd lean
lake exe cache get
python checks/verify.py --no-cache --replay
```

The script builds the library, runs eight checks and replays the logical
declarations with `leanchecker --fresh`. It writes a report to
`.lake/verification/verified.json`. For a shorter inspection after building,
run `lake env lean checks/Claims.lean` and `lake env lean checks/Scope.lean`.
The former [applies the theorems at their stated types](lean/checks/Claims.lean).
The latter prints their statements and assumptions.

The [verification record](verification/lean-audit-20261224.json) covers
2,435 project modules and 87,111 distinct declarations. The
[dependency check](verification/logs/Dependencies.log) reports only
`propext`, `Classical.choice` and `Quot.sound`. The [Korean review](verification/lean-review-20261224.md)
documents three runs, including the comparison of two compiled files that
differed across builds. [File hashes](source.sha256) are relative to
`lean/`. The [summary](audit.json) identifies the proof inputs and the
main theorem.

## Build the paper

With the LNCS class (`llncs.cls`), pdfLaTeX and latexmk installed, run
the following from the repository root. The references are included in
the source.

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

## Version and authorship

The [first version](https://github.com/sunyeop/owfcommit-lean/tree/lean-v1)
took several intermediate bounds and implementation guarantees as additional
hypotheses. The current main theorem derives the results from evaluation and
one-wayness in the stated model. The [Korean guide](lean/README.md)
maps each step to its Lean module.

Sunyeop Kim and OpenAI Codex worked jointly on the technical development.
Codex drafted most of the manuscript. The author reviewed parts of the
work. The formal checks are documented separately above.
