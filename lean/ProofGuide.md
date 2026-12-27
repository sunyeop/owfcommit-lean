# Reading the Lean proof

The paper constructs a bit commitment from a post-quantum one-way function.
The same commitment works for every bit of a string and every entry of the
adjacency matrix in the statistical zero-knowledge argument for NP.

| Starting point | What to inspect |
| --- | --- |
| [`OwfCommit.Theorems.commitments_and_zk`](OwfCommit/Theorems.lean) | The hypotheses on a classical evaluator and uniform quantum inverters, followed by the guarantees for bits, strings and NP relations. |
| [`OwfCommit.CircuitTheorems.commitments_and_zk`](OwfCommit/CircuitTheorems.lean) | The security experiments for uniform circuits and the cost of generating and running them. Follow the fields of `Result` in the same file. |

In both formulations, a deterministic polynomial-time machine computes
$f_n$ on every $n$-bit input. Given $1^n$ and $f_n(x)$ for uniform $x$,
an inverter succeeds if it returns **any** $n$-bit preimage of $f_n(x)$.
[The experiment](OwfCommit/Model/PostQuantumOWF.lean) treats aborts and answers of the
wrong length as failures. The negligible success probability of every
uniform quantum polynomial-time inverter is a hypothesis. The
[one-wayness equivalence](OwfCommit/Circuits/OneWayness.lean) keeps the same function
family and output widths.

## The two security experiments

The order of quantifiers in [the definitions](OwfCommit/Model/CommitmentGames.lean) explains
why the proof needs two different arguments.

* **Statistical hiding.** A common negligible error bounds the trace distance
  between the receiver's views for the two bits, even for a computationally
  unbounded receiver. Its initial state can be entangled with a reference
  and is independent of the sender's fresh coins. The comparison includes
  the transcript and the abort flag.
* **Collapse-binding.** Fix a uniform sender and distinguisher across security
  parameters. The absolute difference between their acceptance probabilities
  in the two opening experiments must be negligible. The bound may depend on
  the program.

The key operation in the second experiment is `OpeningTest.challengeState`.
In the matrix of the opening state, verification removes entries whose row
or column describes an invalid opening. Measuring the bit then removes
entries across different bit values. Two distinct witnesses to the same
bit can still interfere. Verification leaves the accepted state
subnormalized, so rejection contributes zero to the acceptance probability.

## Why a grid of trees suffices for hiding

For a uniform input $X$, an image of probability $2^{-t}$ has $2^{n-t}$
preimages. The [two phases](../paper/sections/construction.tex) use the
randomness in $f_n(X)$ first and the remaining randomness in $X$ after the
first opening. Interactive hashing at each leaf gives the sender a private index.
Each parent repeats the procedure on the concatenated indices of its
children. [Back substitution](OwfCommit/Hashing/InteractiveHashing.lean) recovers the label
from the private index and public transcript. The [honest opening proof](OwfCommit/Trees/NativeHonestTree.lean)
then shows that the verifier accepts.

How many bits can each phase use? The answer depends on the function.
The [leaf threshold lemma](OwfCommit/Extraction/SourceBucket.lean) gives two sets covering the
inputs, with enough randomness for the respective phases and overlap of at
least $1/n$. [The induction on seven children](OwfCommit/Commitment/OverlapInduction.lean)
doubles the guaranteed overlap at each level until the bound reaches
$1/14$. For a suitable tuple of thresholds the two root indices are nearly
uniform given the receiver's respective views. The
[second view](OwfCommit/Opening/OpenedRecursion.lean) includes the entire first opening.

The sender need never identify this tuple. It [shares the bit by XOR](OwfCommit/Opening/HonestOpening.lean)
across the [public grid](OwfCommit/Trees/ProtocolGrid.lean) and [repeats each share](OwfCommit/Commitment/SharedCommitment.lean).
Changing the share at a hiding tuple changes the parity. A hybrid over its
copies bounds the cost even if the receiver keeps its workspace.
[The passage to a quantum view](OwfCommit/Commitment/ReceiverSimulation.lean) uses the receiver's
state along each classical history, including its correlations with the
reference. [The honest algorithms](OwfCommit/Protocol/HonestImplementation/Timing.lean) have
worst-case polynomial running time.

In branch one of the [bit protocol](../paper/sections/bit_protocol.tex),
the receiver sees both a masked string and a compressed hash of the
original string. The [paper](../paper/sections/tcr.tex) uses the leftover
hash lemma to show that a fresh one-bit hash still gives a nearly uniform
mask. Lean obtains the [same bound](OwfCommit/Commitment/MaskHiding.lean) by computing a
second moment on each fiber of the compression function. Compressing by
at least $n$ bits gives an error of at most $2^{-n/2}$ for this step.

## Why recording works for binding

Binding must hold at **every** tuple. Start with the
[parity identity](OwfCommit/Commitment/XorHybrid.lean) in the [assembly proof](../paper/sections/assembly.tex).
Let $\rho_0$ be the subnormalized state after global verification and
$\rho_j$ the result of applying phase flips to the first $j$ shares. Write
$\mathcal E_j$ for dephasing share $j$ and $\mathcal E_{\rm par}$ for
dephasing their parity. For $G$ shares,

$$
\rho_0-\mathcal E_{\rm par}(\rho_0)
  =\sum_{j=1}^{G}\bigl(\rho_{j-1}-\mathcal E_j(\rho_{j-1})\bigr).
$$

Each summand equals $(\rho_{j-1}-\rho_j)/2$. Applying the final acceptance
effect turns the identity into a sum of signed gaps. Sampling a share from
a [padded range](OwfCommit/Binding/Ordered/OrderedPublic.lean) divides the gap by the size of that
range. Padding indices contribute zero.

### What must be known before the hash key arrives?

For a copy of the selected share $b$, follow the
[four messages](OwfCommit/Commitment/TwoPhaseCommitment.lean) in the [bit protocol](../paper/sections/bit_protocol.tex).
The sender masks a string $\sigma$ with the first root index, the receiver
sends a hash key $K$, the sender returns $y=H_K(\sigma)$, and the receiver
chooses a branch. The reduction needs a target **before** seeing $K$.
It runs private trials between the mask and the key, records a list of
strings, and samples a position from the list padded to length $W$.

* **A listed string $a$ hashes to $y$.** In branch one the sender sends a
  one-bit hash $h$ and $p=b\oplus h(\sigma)$. If the sampled entry is $a$,
  a valid opening to the bit opposite $p\oplus h(a)$ exhibits a collision.
  The chance of sampling a matching entry is at least $1/W$.
* **No listed string hashes to $y$.** In branch two every accepted first
  opening reveals a string outside the list. The proof bounds the joint
  probability of such an opening and a successful change of bit.

The [reflection bound](OwfCommit/Quantum/ReflectionBound.lean) explains the change of bit.
Let $E$ be the projector for the distinguisher's dilated acceptance test.
For distinguishing gap $d$, measure the bit, apply $I-2E$ and check for a
valid opening of the opposite bit. This succeeds with probability at least $4d^2$, counting
rejections as failures. In branch one at least one of these openings
disagrees with the bit determined by $a$. In a private trial the reduction
draws a fresh key, forces branch two, and records the string only when
both openings verify for opposite values of the share.

### How much can the trials reveal?

1. **Record at the leaves.** All first-phase leaf interactions precede
   the parent challenges. A [leaf trial](../paper/sections/source_recording.tex)
   simulates the continuation, then measures the index $z$ and a short
   fingerprint $g(f_n(x))$ at a random leaf with fresh hash $g$.
   Witnesses with the same index and fingerprint can remain in superposition.
   The analysis keeps the [first qualifying index](OwfCommit/Recording/Coverage/LoggedCandidates.lean)
   at each leaf. A record qualifies if an image of sufficiently high
   probability fits both the label and the fingerprint. Call such images heavy.
2. **Count candidates.** The leaf records and first-phase transcript
   define a set of possible root strings for the analysis. The reduction
   never enumerates it. The [induction on tuples](OwfCommit/Trees/SubtreeTupleLaw.lean)
   gives a [root bound](OwfCommit/Recording/Coverage/RecordedRootMean.lean) of $25$ in expectation
   where the [paper](../paper/sections/parent_recording.tex) uses $32$.
   The list actually written by the reduction has at most $W-1$ entries.
3. **Bound misses and disturbance.** A [uniform stopping position](OwfCommit/Recording/RecordingCoverage.lean)
   limits the probability of seeing a candidate for the first time.
   A successful trial outside the set requires either a missed heavy
   index or a [second-phase exception](OwfCommit/Binding/Reduction/RecordedBindingBound.lean).
   Two different qualifying indices at a leaf would, if frequent enough,
   yield [an inverter](OwfCommit/Extraction/CHV/MeasuredTransfer.lean). The
   [estimation and repair proof](OwfCommit/Recording/RepairBounds/Endpoint.lean) bounds
   the loss in the final test. [Grouping outcomes](OwfCommit/Recording/GroupedRepair.lean)
   lets this bound depend on the expected candidate count.

### Which parts are specific to this construction?

The [partial-measurement theorem](../paper/sections/source.tex) applies to
a general class of experiments. Lean proves the
[quantitative lower bound](OwfCommit/Extraction/SuccessBound/Endpoint.lean) needed by these
recording experiments, with [the label widths](OwfCommit/Extraction/CHV/PaperEndpoint.lean)
of this construction. The paper applies extraction once to a mixture of public
positions. Lean first derives a gain for each position whose score
exceeds a threshold, then [averages those gains](OwfCommit/Extraction/CHV/FixedCHVPooled.lean)
over the shares and copies, assigning zero to padding.

The paper chooses recording parameters by assuming an inverse-polynomial
gap on infinitely many lengths. Lean fixes
an exponent $k$, chooses [explicit iteration counts](OwfCommit/Binding/Reduction/PublicModelSchedule.lean)
and bounds [each sign of the gap](OwfCommit/Binding/NativePreparedCommitment.lean)
eventually by $(n+1)^{-k}$. The finite estimates differ even though they
give the same negligibility conclusion.

The [target hash](../paper/sections/tcr.tex) also comes from the one-way
function. Follow the [one-bit compression](OwfCommit/Hashing/TargetReduction/Core.lean) through
the [family of iterated hashes](OwfCommit/Hashing/TargetReduction/Packet.lean). The
[conditional binding proof](OwfCommit/Protocol/Construction/Endpoint.lean) needs an
implementation of the response to a fresh key and of the averaged
experiments. The [response construction](OwfCommit/Protocol/Construction/Responses.lean)
and [binding theorem](OwfCommit/Protocol/ProtocolSecurity.lean) discharge those conditions for
the procedures used here. The [fixed execution theorem](OwfCommit/Model/FixedExecution.lean)
then applies to the public commitment.

## Strings and the public length

The [string corollary](../paper/sections/assembly.tex) runs the bit commitment
sequentially with independent honest coins. [Hiding](OwfCommit/Strings/Hiding.lean)
follows by changing the bits of two equal-length strings successively.
For binding, verify the whole opening and dephase one message bit at a time.
The differences in acceptance probabilities telescope to the string gap.
If the parties can compute the public length from $1^n$, the
[binding reduction](OwfCommit/Strings/Security.lean) samples a position before the
first commitment and uses the real receiver there.

A public length can be [polynomially bounded without being efficiently computable](OwfCommit/Circuits/Honest/PublicLength.lean).
When the parties receive it as input, averaging signed gaps over possible
lengths could cancel them. The [squared-gap inequality](OwfCommit/Strings/External/Positive.lean)
uses a nonnegative one-bit score for each length and position. For a string
of length $m$, the square of its gap is at most $2m$ times the sum of the
$m$ expected scores. A uniform reduction can now sample both the length
and the position from a polynomially bounded range.

In the [public-length theorem](OwfCommit/Circuits/Consequences.lean), the sender receives
the length before the interaction. Lean also proves
[a common negligible bound](OwfCommit/Strings/External/SignalSimultaneous.lean) for a fixed
uniform sender across all allowed pairs of an initial unary signal and an
actual number of commitments. The two numbers may differ and may be
[correlated before interaction](OwfCommit/Strings/External/SignalComplete.lean). The proof
requires that the number of commitments be fixed before the transcript
develops.

## From commitments to statistical zero knowledge

The [NP argument](../paper/sections/zero_knowledge.tex) starts from a
polynomial witness bound and a machine deciding the relation. Lean constructs
the [witness-preserving reduction](OwfCommit/Arguments/Reduction/NPReduction.lean) to directed Hamiltonian
cycle and [converts it to an undirected graph](OwfCommit/Arguments/Graph/DirectedHamiltonian.lean).
The prover commits to a relabeled adjacency matrix, then opens the whole
matrix or just the edges of a spanning cycle. [Perfect completeness](OwfCommit/Protocol/MeasuredArgument.lean)
holds for every honest witness.

**Soundness.** The [generator](OwfCommit/Circuits/Printing/Origin.lean) must output a false
statement on every branch of positive probability. Its output may be
correlated with the prover's private quantum state. On a false graph,
accepting answers to the two challenges must disagree on an edge.
The [single-challenge proof](OwfCommit/Arguments/Soundness/NativeWireSoundness.lean) uses collapse-binding
to measure matrix entries while preserving coherence among witnesses to a
fixed entry. Acceptance is at most $1/2$ plus a negligible term, averaged
over generation and interaction. [Sequential repetition](OwfCommit/Arguments/Soundness/SequentialSoundness.lean)
makes this probability negligible.

**Simulation.** A simulator without a witness guesses the challenge. For
the cycle challenge it commits to the matrix of a random spanning cycle.
Hiding lets it change the unopened entries. The
[forward computation](OwfCommit/Simulation/RoundSchedule/Schedule.lean) includes the response
on the matching branch. Let $J$ be its isometry, $P$ the match projector
and $S_Q=I+(i-1)Q$ the phase shift for a projector $Q$. The
[rewinding identity](OwfCommit/Simulation/QuantumRewinding.lean) is

$$
S_{JJ^\dagger}S_P J=(i-1)PJ+iJ(I-2J^\dagger P J).
$$

Hiding makes $J^\dagger P J$ close to $I/2$. The second term is small,
and the first has the desired factor of two in the density matrix.
These two phase shifts suffice for each round.

For each verifier, one simulator works across witnesses. At each polynomial
bound on statement length, a common negligible trace-distance bound covers
all true inputs within that bound, all witnesses and all initial joint states,
including the untouched reference. The [retained output](OwfCommit/Simulation/RetainedOutput.lean)
can include messages the verifier saves. A [separate recorder](OwfCommit/Circuits/Transcript/Install.lean)
copies public messages and abort information during the interaction, so
the simulated view can also include messages the verifier later discards.

## Which direction of circuit simulation is needed?

Both models use classical messages, uniform worst-case polynomial time and
the gates H, T, X, CNOT, Toffoli and their inverses. A
[uniform generator](OwfCommit/Circuits/Uniform/CanonicalFamily.lean) prints gate addresses
and widths from a unary size parameter. The proof charges for generating
the circuit and for running it.

* To **use circuit one-wayness**, implement every finite-control inverter
  by a circuit. The [flagged output](OwfCommit/Circuits/Inverters/FlagRepair.lean) preserves
  the distribution of candidates and aborts at each input. The reverse
  construction gives the equivalence of hypotheses above.
* To **prove security for circuit participants**, translate them to finite
  programs. Matching an acceptance probability alone would lose information
  used in later rounds. Lean compares [retained branch states](OwfCommit/Circuits/Printing/Outcome.lean),
  [support of the statement generator](OwfCommit/Circuits/Printing/False.lean) and
  [complete verifier sessions](OwfCommit/Circuits/Printing/SessionView.lean).
* To **prove efficiency**, compile the [honest procedures](OwfCommit/Circuits/Frontier/Honest.lean)
  and the [simulator](OwfCommit/Circuits/Printing/Machine.lean) to circuits. The
  [channel equality](OwfCommit/Circuits/Printing/Complete.lean) preserves the chosen
  simulator's action even on inputs entangled with a reference. The
  comparison of real and simulated views still has negligible statistical error.

How can a fixed circuit execute an adaptive program? The
[compilation of one call](OwfCommit/Circuits/Printing/Adaptive.lean) keeps a coherent
record of intermediate measurements. At fixed public size, the bit sender and graph prover
can each use [one initial list and one repeated list](OwfCommit/Circuits/Printing/Lists.lean)
of gates. The verifier can use a list fixed by its input size. Inputs and
measured outcomes can still vary across calls. To let a participant read
every measured bit even when a public query fills the input port, the
[construction](OwfCommit/Circuits/Printing/Extend.lean) enlarges the port using a proved
bound on reachable queries. For the [soundness comparison](OwfCommit/Circuits/Printing/FullReadoutSecurity.lean)
in this direction, the compiler takes the graph reduction and protocol
as given.

Controlled evaluation illustrates what exact simulation means here.
The [paper](../paper/sections/preliminaries.tex) implements controlled
reversible evaluation with two forward calls. Lean
[compiles the mask](OwfCommit/Circuits/Simulation/OracleControl.lean) $(b,x)\mapsto b\land f_n(x)$
from the classical evaluator. The [joint operator equality](OwfCommit/Circuits/Simulation/Oracle.lean)
includes the off-diagonal blocks between different control values and
an arbitrary reference.
