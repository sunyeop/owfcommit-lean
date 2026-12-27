import OwfCommit.Circuits.Participants.VerifierCostAttempts
import OwfCommit.Protocol.Construction.Endpoint
import OwfCommit.Arguments.Reduction.UniformDirectedCompiler

/-!
# A polynomial clock for the network's real verification

The same generator and selector tables work for every statement, input
dimension, stopping point, reference and repetition count. At the source
the clock also pays for the statement reduction and the public register.
Translation of the witness and preparation of prover messages belong to
the prover.
-/
namespace OwfCommit.CircuitVerifierCost

open ArgumentReduction ClassicalInteraction HamiltonianProtocol MatrixGuess SequentialSoundness
open CircuitModel (Network)
open CircuitSelector (Tables Source)
open WordAlgorithmGrowth (Poly)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open InputSizedVerifier (native)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound
  InverterTapeTheorem.family

variable {K : ReductionModel} {R : Relation}

structure Efficient (D : WitnessPreservingReduction K R) (B : Network)
    (P : BitProtocol) (T : Tables) : Prop where
  rounds : Poly id P.rounds
  graph_bound : ∃ c k : ℕ, ∀ n h g d,
    graphTime B T P n h g d ≤ c * (SimulatorCost.size n h d)^k
  source_bound : ∃ c k : ℕ, ∀ n x d,
    time D B T P n x d ≤ c * (SourceSimulator.inputSize n x d)^k
  execution : ∀ (S : RoundFamily native) (select : Network → Hardware) n x w d,
    Metered D B T P n x d ((Network.views D S select).real B P n x w d)
  repetitions : ∀ (S : RoundFamily native) (select : Network → Hardware) n x d ws j,
    ∃ l, Path B ((repeated D B P S select n x d ws).kraus () j) l ∧
      l.length ≤ ws.length * (calls P n (D.target n x).vertices + 1) ∧
      ws.length * K.graphTime D.program n x + cost B T l ≤ ws.length * time D B T P n x d

def Certified (D : WitnessPreservingReduction K R) (P : BitProtocol) : Prop :=
  ∀ B : Network, ∃ (T : Tables) (H : T.Implements (Source.network B)),
    H.replace B.denote = B.denote ∧ Efficient D B P T

theorem total (D : WitnessPreservingReduction K R) (P : BitProtocol)
    (p : Poly id P.rounds) : Certified D P := by
  intro B
  obtain ⟨T,H,same⟩ := CircuitSelector.network B
  exact ⟨T,H,same,p,graph_poly B T P H p,polynomial D B T P H p,
    real D B T P,attempts D B T P⟩

theorem constructed {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)
    (D : WitnessPreservingReduction K R) : Certified D (protocol hf) := by
  obtain ⟨E⟩ := (ProtocolConstructionEndpoint.honest_efficiency_correctness_hiding hf).1
  exact total D _ E.scale.rounds

/-- Here the number of vertices is the concrete port expansion of the
decoded output of the statement compiler, including its extra vertex. -/
theorem compiler_time (C : Compiler R) (B : Network) (T : Tables) (P : BitProtocol)
    (n : ℕ) (x : Message) (d : ℕ) :
    let y := C.toBinary.statement n x
    let h := ((DirectedHamiltonian.decodeGraph y).1 + 1) * 3
    let s := n + h + Nat.clog 2 (d * 2^(2*x.length+1)) + 1
    time C.toBinary.toReduction B T P n x d =
      C.toBinary.statementTime n x + DirectedHamiltonian.graphClock y +
      SourceSimulator.registerCost x +
      logSquaredRounds n * (entries h * P.rounds n + 2) * unitCost B T s := by
  dsimp only
  rw [time,size_eq]
  rfl

theorem certified {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (C : Compiler R) :
    Certified C.toBinary.toReduction (protocol hf) :=
  constructed hf C.toBinary.toReduction

/-- A single polynomial bounds the charged paths at every source size.
The number of attempts multiplies that same bound, even when the register
is retained between attempts. -/
theorem worst_case {m : ℕ → ℕ} {f : FunctionFamily m} (hf : Secure f)
    (C : Compiler R) (B : Network) :
    ∃ (T : Tables) (H : T.Implements (Source.network B)) (c k : ℕ),
      H.replace B.denote = B.denote ∧
      ∀ (S : RoundFamily native) (select : Network → Hardware) (n : ℕ) (x : Message)
        (d : ℕ) (ws : List Message) j, ∃ l,
        Path B ((repeated C.toBinary.toReduction B (protocol hf) S select n x d ws).kraus () j) l ∧
        l.length ≤ ws.length * (calls (protocol hf) n
          (C.toBinary.toReduction.target n x).vertices + 1) ∧
        (l.map (Event.arrayCost B T)).sum ≤ cost B T l ∧
        ws.length * (C.toBinary.statementTime n x +
          DirectedHamiltonian.graphClock (C.toBinary.statement n x)) + cost B T l ≤
          ws.length * (c * (n + x.length + Nat.clog 2 d + 1)^k) := by
  obtain ⟨T,H,same,E⟩ := certified hf C B
  obtain ⟨c,k,bound⟩ := E.source_bound
  refine ⟨T,H,c,k,same,?_⟩
  intro S select n x d ws j
  obtain ⟨l,path,len,bill⟩ := E.repetitions S select n x d ws j
  exact ⟨l,path,len,arrayTotal_le B T l,bill.trans (Nat.mul_le_mul_left _ (bound n x d))⟩

end
end OwfCommit.CircuitVerifierCost
