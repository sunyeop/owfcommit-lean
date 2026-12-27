# The Lean development

[Proof guide](ProofGuide.md) · [한국어 증명 안내](ProofGuide.ko.md) · [균일 양자 회로](CircuitGuide.ko.md) · [원고와 증명 대조](../docs/ProofMap.ko.md) · [Paper](../paper/owf-commitments.pdf)

The two entry points prove the commitment and NP argument theorems
in the same library. [Theorems.lean](OwfCommit/Theorems.lean) starts
from a clocked finite-control evaluator and machine one-wayness.
[CircuitTheorems.lean](OwfCommit/CircuitTheorems.lean) uses uniform
circuits and gives a record of security and cost guarantees.

```lean
import OwfCommit.Theorems
import OwfCommit.CircuitTheorems

#check OwfCommit.Theorems.commitments_and_zk
#check OwfCommit.CircuitTheorems.commitments_and_zk
#check OwfCommit.CircuitConsequences.owf_iff_machine
#check OwfCommit.PrintedCircuit.Static.exact_interactive_simulation
#check OwfCommit.CircuitTheorems.of_machine_one_wayness
#check OwfCommit.CircuitTheorems.Result.precomputed_verifier_and_both_readers
```

Use `import OwfCommit` to include all examples, alternative interfaces
and auxiliary results. The folders group files by topic. Most project
declarations use the `OwfCommit` namespace. A mathematical namespace
can span several modules.

## How the results fit together

One deterministic polynomial-time machine evaluates $f_n$ correctly
on every $n$-bit input at every length $n$. For a uniform $n$-bit
string $x$, each uniform quantum polynomial-time inverter given $1^n$
and $f_n(x)$ finds an $n$-bit preimage with negligible probability. The
[one-wayness equivalence](OwfCommit/Circuits/OneWayness.lean) keeps
the function family fixed. The
[theorem starting from machine one-wayness](OwfCommit/CircuitTheorems.lean#L353)
also identifies the resulting bit protocol.

In the [circuit definition](OwfCommit/Circuits/Uniform/CanonicalFamily.lean),
the printer receives $1^n$ and the circuit receives $f_n(x)$ on its input
wires. Each circuit returns a candidate. An [extended interface](OwfCommit/Circuits/Consequences.lean#L41)
adds a failure flag, so the correspondence can preserve the full output
distribution of an inverter that sometimes rejects.

| Question | Direction used in the proof | Source |
| --- | --- | --- |
| Does circuit one-wayness suffice? | Implement each machine inverter by a circuit. | [Inverters](OwfCommit/Circuits/Inverters), [equivalence](OwfCommit/Circuits/OneWayness.lean) |
| Is the converse true? | Run each uniform circuit inverter in the fixed machine model, preserving the distribution of its answers. | [Uniform circuits](OwfCommit/Circuits/Uniform), [gate access](OwfCommit/Circuits/GateLists) |
| Do the computational security guarantees cover circuit participants? | Convert the sender, statement generator and prover into the machine experiments. Preserve correlations and the condition that every generated statement is false. | [Simulation](OwfCommit/Circuits/Printing/Bridge.lean), [games](OwfCommit/Circuits/Printing/Games.lean) |
| How do honest parties and the simulator run? | Compile their procedures into circuits and bound generation, execution and readout for every branch. | [Honest execution](OwfCommit/Circuits/Honest), [simulator](OwfCommit/Circuits/Printing/Complete.lean), [cost](OwfCommit/Circuits/Printing/Clock.lean) |

For an interactive call, the input size and the bound on the private
register determine the available wires. Classical control can depend on
measurement outcomes. [Precomputed lists](OwfCommit/Circuits/Printing/Lists.lean)
choose the gate lists before interaction using the public bounds. The
[full-readout experiment](OwfCommit/Circuits/Printing/FullReadoutSecurity.lean)
keeps the measurement outcomes on a separate tape, including when the
public input fills its allotted space.

The simulator implements a channel on the auxiliary input while leaving
the reference untouched. It outputs the private register and a record
of the public events. The [comparison](OwfCommit/Circuits/Printing/View.lean)
uses a single simulated output for every finite-valued statistic of the
record. Generating and reading the record have polynomial time bounds.
An arbitrary statistic applied afterwards can be computationally expensive.

## Source guide

| Part of the proof | Modules |
| --- | --- |
| Security definitions, control programs and one-wayness | [Model](OwfCommit/Model), [Machines](OwfCommit/Machines), [OneWayness](OwfCommit/OneWayness) |
| Instruments, measurements, transcript states and opening tests | [Quantum](OwfCommit/Quantum), [Opening](OwfCommit/Opening) |
| Hash families, threshold trees, hiding and protocol construction | [Hashing](OwfCommit/Hashing), [Trees](OwfCommit/Trees), [Commitment](OwfCommit/Commitment), [Protocol](OwfCommit/Protocol) |
| Recording and repair, extraction, collapse-binding | [Recording](OwfCommit/Recording), [Extraction](OwfCommit/Extraction), [Binding](OwfCommit/Binding) |
| Generated lengths and public lengths supplied at the start | [Strings](OwfCommit/Strings), [external input](OwfCommit/Strings/External) |
| NP reductions, soundness, simulation and separate public logs | [Arguments](OwfCommit/Arguments), [Simulation](OwfCommit/Simulation), [Transcripts](OwfCommit/Transcripts) |
| Uniform circuit families, measurement and adaptive control | [Circuits](OwfCommit/Circuits), [Turing machines](OwfCommit/Circuits/Turing), [printing](OwfCommit/Circuits/Printing) |
| The imported CSLib circuit language | [Frontier](OwfCommit/Frontier), [source and license](third_party/cslib-frontier/README.md) |

## Build and inspect

Use Lean and Lake from [lean-toolchain](lean-toolchain). The
[manifest](lake-manifest.json) pins Mathlib and its dependencies.
Run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean checks/Claims.lean
lake env lean checks/Scope.lean
```

[Claims.lean](checks/Claims.lean) applies the theorems at explicit
types. [Scope.lean](checks/Scope.lean) prints declarations and
assumptions. [Axioms.lean](checks/Axioms.lean) lists the individual
axiom queries. [Dependencies.lean](checks/Dependencies.lean) follows
types and bodies from all library modules, including private and
generated declarations. It checks that the umbrella imports all
library sources.

For the full audit, use Python 3.11 or newer and run

```sh
python -m unittest discover -s checks -p "test_*.py"
python checks/verify.py --no-cache --replay
```

[verify.py](checks/verify.py) builds the library, runs every registered
Lean check and records the proof input digest before and after the run.
The replay option invokes `leanchecker -v --fresh OwfCommit`. The report
and logs are in `.lake/verification/`. The `--jobs` option sets the number
of Lean worker threads. For a fresh build of the local sources, start
from a new checkout and fetch the dependency cache first.

See the [verification record](../verification/README.md) for the checks
on this edition and the [proof map tools](../docs/map/README.md) for the
separate extraction of source ranges and proof references.
