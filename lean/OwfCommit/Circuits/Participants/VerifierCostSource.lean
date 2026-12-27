import OwfCommit.Circuits.Participants.VerifierCostRound

/-!
# From the graph schedule to the source verifier

The graph and the size of the enlarged private register are those of
`CompiledViews.model`. The input dimension is arbitrary. No reference
dimension or witness length enters the verifier clock.
-/
namespace OwfCommit.CircuitVerifierCost

open ArgumentReduction ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open MatrixGuess SequentialSoundness
open CircuitModel (Network)
open CircuitSelector (Tables Source)
open WordAlgorithmGrowth
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open InputSizedVerifier (native)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

open private OwfCommit.CompiledViews.sourceInstrument from OwfCommit.Simulation.CompiledViews

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (B : Network) (T : Tables) (P : BitProtocol)

def graphTime (n h : ℕ) (_g : Graph h) (d : ℕ) :=
  calls P n h * unitCost B T (SimulatorCost.size n h d)

def size (n : ℕ) (x : Message) (d : ℕ) :=
  SimulatorCost.size n (D.target n x).vertices (d * StatementRegister.width x)

theorem size_eq (n : ℕ) (x : Message) (d : ℕ) :
    size D n x d =
      n + (D.target n x).vertices + Nat.clog 2 (d * 2^(2*x.length+1)) + 1 := by
  rw [size,SimulatorCost.size,StatementRegister.width_eq_pow]

theorem size_le (n : ℕ) (x : Message) (d : ℕ) :
    size D n x d ≤
      n + (D.target n x).vertices + (Nat.clog 2 d + 2*x.length + 1) + 1 :=
  Nat.succ_le_succ (Nat.add_le_add_left (StatementRegister.padded_clog_le x d) _)

def time (n : ℕ) (x : Message) (d : ℕ) :=
  K.graphTime D.program n x + SourceSimulator.registerCost x +
    calls P n (D.target n x).vertices * unitCost B T (size D n x d)

theorem graph_poly (H : T.Implements (Source.network B)) (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n h g d, graphTime B T P n h g d ≤ c * (SimulatorCost.size n h d)^k := by
  let r : ℕ × ℕ × ℕ → ℕ := fun i => i.1 + i.2.1 + Nat.clog 2 i.2.2
  have n : Poly r Prod.fst := (self r).mono (by intro i; unfold r; omega)
  have v : Poly r (fun i => i.2.1) := (self r).mono (by intro i; unfold r; omega)
  have a : Poly r (fun i => logSquaredRounds i.1) :=
    ((n.add (const r 1)).pow 2).mono fun i => logSquaredRounds_le i.1
  have e : Poly r (fun i => entries i.2.1) := (v.pow 2).mono fun i =>
    (ProtocolCost.edgeOrder_length _).le.trans (ProtocolCost.card_edges_le _)
  have t := (p.restrict (fun i : ℕ × ℕ × ℕ => i.1)).raise n
  have u := ((unit_poly H).restrict (fun i : ℕ × ℕ × ℕ => r i + 1)).raise
    ((self r).add (const r 1))
  obtain ⟨c,k,h⟩ := (a.mul ((e.mul t).add (const r 2))).mul u
  exact ⟨c,k,fun n v _ d => h (n,v,d)⟩

theorem polynomial (H : T.Implements (Source.network B)) (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n x d, time D B T P n x d ≤ c * (SourceSimulator.inputSize n x d)^k := by
  let gt := fun _ : Unit => graphTime B T P
  have gp : SimulatorCost.Polynomial (id : Unit → Unit) gt := fun _ => graph_poly B T P H p
  exact (SourceSimulator.registerClock D gt).polynomial gp ()

theorem restricted (H : T.Implements (Source.network B)) (p : Poly id P.rounds)
    (x : ℕ → Message) (d : ℕ → ℕ) (px : Poly id fun n => (x n).length)
    (pd : Poly id fun n => Nat.clog 2 (d n)) :
    Poly id (fun n => time D B T P n (x n) (d n)) := by
  obtain ⟨c,k,h⟩ := polynomial D B T P H p
  exact ((const id c).mul (((((self id).add px).add pd).add (const id 1)).pow k)).mono
    fun n => h n (x n) (d n)

def Metered (n : ℕ) (x : Message) (d : ℕ) (I : Instrument Unit d) : Prop :=
  ∀ j, ∃ l, Path B (I.kraus () j) l ∧ l.length ≤ calls P n (D.target n x).vertices + 1 ∧
    K.graphTime D.program n x + cost B T l ≤ time D B T P n x d

theorem wrap (n : ℕ) (x : Message) (d : ℕ)
    {I : Instrument Unit (d * StatementRegister.width x)}
    (h : Within B (size D n x d) (calls P n (D.target n x).vertices) I) :
    Metered D B T P n x d (OwfCommit.CompiledViews.sourceInstrument x d I) := by
  intro j
  let ij : Fin (I.rank ()) × Fin (StatementRegister.width x) := finProdFinEquiv.symm j
  obtain ⟨l,path,len,work⟩ := h.time T () ij.1
  refine ⟨.register x :: l,.wrap x d ij.2 path,Nat.succ_le_succ len,?_⟩
  change _ + (SourceSimulator.registerCost x + cost B T l) ≤ _
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_left work _

/-- Cost for the real channel with the verifier network as given. In
particular there is no promise on the private input or measurement label
and no complexity assumption on the simulator chosen for this network. -/
theorem real (S : RoundFamily native) (select : Network → Hardware)
    (n : ℕ) (x w : Message) (d : ℕ) :
    Metered D B T P n x d ((Network.views D S select).real B P n x w d) := by
  unfold Network.views CompiledViews.model
  dsimp only
  cases h : D.translate n x w with
  | none =>
    intro j
    exact ⟨[],.idle d,Nat.zero_le _,(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
  | some π =>
    apply wrap
    exact graph B P n _ (D.target n x).graph (orderedCycle π) (d * StatementRegister.width x)

end
end OwfCommit.CircuitVerifierCost
