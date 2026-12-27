import OwfCommit.Circuits.Transcript.Action
import OwfCommit.Circuits.Adaptive.VerifierFamily

/-!
# Original verifier instructions on every qubit query

Use an empty measured program for disabled calls. Such a verifier
reports failure without changing the old data. Our new register may
still need to preserve an incoming message on precisely this path.
-/
namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction Matrix ProverInstruments
open CircuitDefer (Program Valid action path start blank)
open CircuitContinuation (Equivalent idle follow idle_follow)
open AdaptiveVerifier (Family Active transport)
open AdaptiveVerifierQuery (Query)
open SharedOpening (decodeReport)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

structure Call (p : ℕ) where
  records : ℕ
  body : Program p records
  ok : Valid body
  answer : Bits records → Message

def Call.stopped (p : ℕ) : Call p := ⟨0,[],by simp [Valid],fun _ => []⟩

def Call.run {p : ℕ} (C : Call p) : Action Message (2^p) :=
  action C.body C.ok (decodeReport ∘ C.answer)

theorem Call.stopped_run (p : ℕ) :
    Equivalent (stopped p).run (idle (2^p)) := by
  intro r K _ ρ
  have empty : ∀ h : Bits 0, h = blank 0 := fun _ => funext fun i => Fin.elim0 i
  have unit : extendReference (2^p) r (1 : Operator (2^p)) = 1 := Matrix.one_kronecker_one
  rw [idle_follow]
  change (∑ i : Fin 1, K none ((stopped p).run.instrument.branch i ρ)) = _
  rw [Fintype.sum_unique]
  simp only [stopped,run,action,Instrument.branch,Finset.univ_unique,Finset.sum_singleton,
    path,List.foldl_nil,start,ite_eq_left (empty _),unit,Matrix.one_mul,
    Matrix.conjTranspose_one,Matrix.mul_one]

theorem transport_stop {p m : ℕ} (a : 2^p = m) :
    Equivalent (transport a (Call.stopped p).run) (idle m) := by
  subst m
  exact Call.stopped_run p

variable (A : Family) (q : Query)

def call : Call (Nat.clog 2 q.round.d) :=
  if h : Active A.coefficient A.degree q then
    ⟨A.records ⟨q,h⟩, A.program ⟨q,h⟩, A.valid ⟨q,h⟩, A.output ⟨q,h⟩⟩
  else Call.stopped _

theorem call_on (h : Active A.coefficient A.degree q) :
    call A q =
      ⟨A.records ⟨q,h⟩, A.program ⟨q,h⟩, A.valid ⟨q,h⟩, A.output ⟨q,h⟩⟩ := by
  rw [call,dite_eq_left h]

theorem call_off (h : ¬ Active A.coefficient A.degree q) :
    call A q = Call.stopped _ := by
  rw [call,dite_eq_right h]

theorem call_run (dim : 2^Nat.clog 2 q.round.d = q.round.d) :
    Equivalent (transport dim (call A q).run)
      (A.target.denote.act q.round.size q.round.d q.encode) := by
  refine Equivalent.trans ?_ (A.target_matches q)
  change Equivalent _ (A.toSource.act q)
  by_cases h : Active A.coefficient A.degree q
  · rw [call_on A q h,AdaptiveVerifier.Source.act,dite_eq_left h]
    exact Equivalent.refl _
  · rw [call_off A q h,AdaptiveVerifier.Source.act,dite_eq_right h]
    exact transport_stop dim

theorem Call.answers {p : ℕ} (C D : Call p) (e : C = D) (h : Bits C.records) :
    ∃ j : Bits D.records, List.ofFn h = List.ofFn j ∧ C.answer h = D.answer j := by
  subst D
  exact ⟨h,rfl,rfl⟩

theorem call_answer_on (a : Active A.coefficient A.degree q) (h : Bits (call A q).records) :
    ∃ j : Bits (A.records ⟨q,a⟩),
      List.ofFn h = List.ofFn j ∧ (call A q).answer h = A.output ⟨q,a⟩ j :=
  Call.answers _ _ (call_on A q a) h

theorem call_answer_off (a : ¬ Active A.coefficient A.degree q) (h : Bits (call A q).records) :
    (call A q).answer h = [] := by
  obtain ⟨_,_,e⟩ := Call.answers _ _ (call_off A q a) h
  exact e

end
end OwfCommit.TranscriptCircuit
