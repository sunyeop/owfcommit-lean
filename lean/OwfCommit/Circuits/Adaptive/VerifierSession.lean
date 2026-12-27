import OwfCommit.Circuits.Adaptive.VerifierRound
import OwfCommit.Circuits.Participants.VerifierCostSource

/-!
# From individual calls to an input-sized bound

The honest prover's classical coins and witness are not parameters of
the bound. The cost of the statement reduction and the extra public
register is charged on each attempt, even if translation fails.
-/
namespace OwfCommit.AdaptiveVerifier.Family

open ArgumentReduction ClassicalInteraction HamiltonianProtocol MatrixGuess
open SequentialSoundness SequentialVerifier
open CircuitContinuation (programs)
open CircuitVerifierCost (calls)
open WordAlgorithmGrowth (Poly self const)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2800

open private OwfCommit.CompiledViews.sourceInstrument
  OwfCommit.CompiledViews.identityInstrument from OwfCommit.Simulation.CompiledViews

variable {K : ReductionModel} {R : Relation} (A : Family)
  (D : WitnessPreservingReduction K R) (P : BitProtocol)

def graphTime (n h : ℕ) (_ : Graph h) (d : ℕ) :=
  calls P n h * A.unitCost (SimulatorCost.size n h d)

theorem graph_poly (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n h g d, A.graphTime P n h g d ≤ c * (SimulatorCost.size n h d)^k := by
  let r : ℕ × ℕ × ℕ → ℕ := fun i => i.1 + i.2.1 + Nat.clog 2 i.2.2
  have n : Poly r Prod.fst := (self r).mono (by intro i; unfold r; omega)
  have v : Poly r (fun i => i.2.1) := (self r).mono (by intro i; unfold r; omega)
  have a : Poly r (fun i => logSquaredRounds i.1) :=
    ((n.add (const r 1)).pow 2).mono fun i => logSquaredRounds_le i.1
  have e : Poly r (fun i => entries i.2.1) := (v.pow 2).mono fun i =>
    (ProtocolCost.edgeOrder_length _).le.trans (ProtocolCost.card_edges_le _)
  have t := (p.restrict (fun i : ℕ × ℕ × ℕ => i.1)).raise n
  have u := (A.unit_poly.restrict (fun i : ℕ × ℕ × ℕ => r i + 1)).raise
    ((self r).add (const r 1))
  obtain ⟨c,k,h⟩ := (a.mul ((e.mul t).add (const r 2))).mul u
  exact ⟨c,k,fun n v _ d => h (n,v,d)⟩

def effort (n : ℕ) (x : Message) (d : ℕ) :=
  K.graphTime D.program n x + SourceSimulator.registerCost x +
    calls P n (D.target n x).vertices * A.unitCost (CircuitVerifierCost.size D n x d)

theorem effort_poly (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n x d, A.effort D P n x d ≤ c * (SourceSimulator.inputSize n x d)^k := by
  let gt := fun _ : Unit => A.graphTime P
  have gp : SimulatorCost.Polynomial (id : Unit → Unit) gt := fun _ => A.graph_poly P p
  exact (SourceSimulator.registerClock D gt).polynomial gp ()

def execute (n : ℕ) (x w : Message) (d : ℕ) : Instrument Unit d :=
  match D.translate n x w with
  | none => OwfCommit.CompiledViews.identityInstrument d
  | some π => OwfCommit.CompiledViews.sourceInstrument x d
      (sequence (List.ofFn (SampledHonest.realRound programs A.verifier P n
        (D.target n x).vertices (D.target n x).graph (orderedCycle π)
        (d * StatementRegister.width x))))

/-- Any schedule whose real rounds run this source has precisely the
same Kraus indexing, independently of the simulator in that schedule. -/
theorem execute_eq (S : Schedule) (B : S.Verifier)
    (h : S.real B P = SampledHonest.realRound programs A.verifier P)
    (n : ℕ) (x w : Message) (d : ℕ) :
    (CompiledViews.model D S.model).real B P n x w d = A.execute D P n x w d := by
  simp only [CompiledViews.model, Schedule.model, h]
  rfl

def Metered (n : ℕ) (x : Message) (d : ℕ) (I : Instrument Unit d) : Prop :=
  ∀ j, ∃ a t, A.Path (I.kraus () j) a t ∧ a ≤ calls P n (D.target n x).vertices ∧
    K.graphTime D.program n x + t ≤ A.effort D P n x d

theorem wrap (n : ℕ) (x : Message) (d : ℕ)
    {I : Instrument Unit (d * StatementRegister.width x)}
    (h : A.Within (CircuitVerifierCost.size D n x d) (calls P n (D.target n x).vertices) I) :
    A.Metered D P n x d (OwfCommit.CompiledViews.sourceInstrument x d I) := by
  intro j
  let ij : Fin (I.rank ()) × Fin (StatementRegister.width x) := finProdFinEquiv.symm j
  obtain ⟨a,t,path,count,work⟩ := h () ij.1
  refine ⟨_,_,.wrap x d ij.2 path,count,?_⟩
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_left (work.trans (Nat.mul_le_mul_right _ count)) _

theorem execution (n : ℕ) (x w : Message) (d : ℕ) :
    A.Metered D P n x d (A.execute D P n x w d) := by
  unfold execute
  cases D.translate n x w with
  | none =>
    intro j
    refine ⟨0,0,.idle d,Nat.zero_le _,?_⟩
    rw [Nat.add_zero]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  | some π =>
    apply A.wrap
    exact Meter.graph A P n _ (D.target n x).graph (orderedCycle π)
      (d * StatementRegister.width x)

def repeated (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) :=
  sequence (ws.map fun w => A.execute D P n x w d)

theorem attempts (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) :
    ∀ j, ∃ a t, A.Path ((A.repeated D P n x d ws).kraus () j) a t ∧
      a ≤ ws.length * calls P n (D.target n x).vertices ∧
      ws.length * K.graphTime D.program n x + t ≤ ws.length * A.effort D P n x d := by
  induction ws with
  | nil =>
    intro j
    exact ⟨0,0,.idle d,Nat.zero_le _,by simp⟩
  | cons w ws ih =>
    intro j
    let B := A.execute D P n x w d
    let I := A.repeated D P n x d ws
    let ij : Fin (B.rank ()) × Fin (I.rank ()) := finProdFinEquiv.symm j
    obtain ⟨a,t,pl,bl,ql⟩ := A.execution D P n x w d ij.1
    obtain ⟨b,u,pr,br,qr⟩ := ih ij.2
    refine ⟨a+b,t+u,.mul pl pr,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add br bl
    · rw [List.length_cons,Nat.succ_mul,Nat.succ_mul]
      omega

theorem worst_case (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) j,
      ∃ a t, A.Path ((A.repeated D P n x d ws).kraus () j) a t ∧
        a ≤ ws.length * calls P n (D.target n x).vertices ∧
        ws.length * K.graphTime D.program n x + t ≤
          ws.length * (c * (n + x.length + Nat.clog 2 d + 1)^k) := by
  obtain ⟨c,k,H⟩ := A.effort_poly D P p
  refine ⟨c,k,fun n x d ws j => ?_⟩
  obtain ⟨a,t,pl,bl,ql⟩ := A.attempts D P n x d ws j
  exact ⟨a,t,pl,bl,ql.trans (Nat.mul_le_mul_left _ (H n x d))⟩

end
end OwfCommit.AdaptiveVerifier.Family
