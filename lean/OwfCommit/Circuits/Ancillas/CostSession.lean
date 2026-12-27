import OwfCommit.Circuits.Ancillas.CostRound
import OwfCommit.Circuits.Ancillas.Cost

/-!
# Kraus paths for statements and repeated fresh-work verification

The same source budget that bounds arbitrary arrays of query histories
bounds every Kraus index of a real execution, including repeated attempts
on distinct witnesses. The statement register is returned after each call.
-/
namespace OwfCommit.FreshAncilla.Family

open ArgumentReduction ClassicalInteraction HamiltonianProtocol MatrixGuess
open SequentialSoundness SequentialVerifier
open CircuitContinuation (programs)
open CircuitVerifierCost (calls)
open WordAlgorithmGrowth (Poly)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2800

open private OwfCommit.CompiledViews.sourceInstrument
  OwfCommit.CompiledViews.identityInstrument from OwfCommit.Simulation.CompiledViews

variable {K : ReductionModel} {R : Relation} (A : Family)
  (D : WitnessPreservingReduction K R) (P : BitProtocol)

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

private theorem transport_kraus {a b : ℕ} (e : a = b) (S : ProverInstruments.Action Message a)
    (T : ProverInstruments.Action Message b) (h : T = AdaptiveVerifier.transport e S)
    (f : T.outcomes = S.outcomes) (i : Fin T.outcomes) (j : Fin (T.instrument.rank i)) :
    ∃ k : Fin (S.instrument.rank (Fin.cast f i)),
      T.instrument.kraus i j =
        (S.instrument.kraus (Fin.cast f i) k).submatrix (Fin.cast e.symm) (Fin.cast e.symm) := by
  subst b
  subst T
  exact ⟨j,rfl⟩

/-- The same selection used to charge the branch and read the report
also indexes the actual source operator, up to the dimension cast. -/
theorem readout_kraus (q : AdaptiveVerifierQuery.Query)
    (i : Fin (A.verifier.act q).outcomes) (j : Fin ((A.verifier.act q).instrument.rank i))
    (p : AdaptiveVerifier.Active A.coefficient A.degree q) :
    let z := A.selection q i p
    (A.verifier.act q).instrument.kraus i j =
      (slice (A.program ⟨q,p⟩) z.1 z.2).submatrix (Fin.cast p.2.symm) (Fin.cast p.2.symm) := by
  obtain ⟨_,eq⟩ := transport_kraus p.2 (A.measured ⟨q,p⟩) (A.verifier.act q)
    (A.active ⟨q,p⟩) (A.outcomes q p) i j
  exact eq

theorem metered_schedule (S : Schedule) (B : S.Verifier)
    (h : S.real B P = SampledHonest.realRound programs A.verifier P)
    (n : ℕ) (x w : Message) (d : ℕ) :
    A.Metered D P n x d ((CompiledViews.model D S.model).real B P n x w d) := by
  rw [A.execute_eq D P S B h]
  exact A.execution D P n x w d

end
end OwfCommit.FreshAncilla.Family
