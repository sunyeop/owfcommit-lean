import OwfCommit.Recording.Roots.CommonPhysicalRoot
import OwfCommit.Model.SenderMachine
import OwfCommit.Protocol.HonestImplementation.Traffic

/-! Every public prefix satisfies the protocol checks. The mask packet and private control also fit the uniform controller output bound. -/
namespace OwfCommit.ControllerBoundBounds

open ClassicalInteraction
open SenderMachine (Program observer interpreter send_lengths)
open HeavyPrefixWorkspace (fixed tree successors)
open CommonPhysicalRoot (masks)
open KeyInjection (Tape)
open HonestImplementationTraffic (Width traceSize)
open WordAlgorithmTrace (record)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1100000
def quota (A : Program) (n j B : ℕ) := j * (4*B+3) + 1 + 2*(observer A).fuel n

section General

variable (C : NativeSenderOpening.Circuit) (S : TwoPhaseCommitment.Schedule) (n : ℕ)
    (R : PublicStop.Rule) (j : ℕ) {B F : ℕ} (width : C.Control → ℕ)
    (init : width C.control ≤ F)
    (send : ∀ i t c o m z, (C.send i t c).report o = some (m,z) → m.length ≤ F ∧ width z ≤ F)
include init send

theorem at_fixed (tape : Tape S n) {t : Transcript} {c : C.Control}
    (h : (t,c) ∈ fixed C S n R tape j) :
    t.length = j ∧ R.valid n t = true ∧ width c ≤ F := by
  induction j generalizing t c with
  | zero =>
    rw [fixed, Finset.mem_singleton] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨rfl,rfl,init⟩
  | succ j ih =>
    rw [fixed] at h
    obtain ⟨⟨s,u⟩,mem,after⟩ := Finset.mem_biUnion.mp h
    obtain ⟨l,_,_⟩ := ih mem
    unfold successors at after
    obtain ⟨o,_,report⟩ := Finset.mem_biUnion.mp after
    cases e : ((C).send j s u).report o with
    | none =>
      simp only [e,Finset.notMem_empty] at report
    | some q =>
      obtain ⟨m,v⟩ := q
      have bound := (send j s u o _ _ e).2
      simp only [e] at report
      split at report
      · rename_i ok
        rw [Finset.mem_singleton] at report
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj report
        exact ⟨by simp [l],ok,bound⟩
      · exact (Finset.notMem_empty _ report).elim

variable (D : Width R n B)

theorem route {t : Transcript} {c : C.Control}
    (h : (t,c) ∈ tree C S n R j) :
    t.length = j ∧ R.valid n t = true ∧ width c ≤ F := by
  obtain ⟨tape,_,mem⟩ := Finset.mem_biUnion.mp h
  exact at_fixed C S n R j width init send tape mem

include D in
theorem tree_size {t : Transcript} {c : C.Control}
    (h : (t,c) ∈ tree C S n R j) :
    (record t).length + width c ≤ j*(4*B+3)+1+2*F := by
  obtain ⟨l,v,w⟩ := route C S n R j width init send h
  have b := traceSize D v l.le

  omega

include D in
theorem mask_size {t : Transcript} {m : Message} {c : C.Control}
    (h : (t,m,c) ∈ masks C S n R j) :
    (record t).length + m.length + width c ≤ j*(4*B+3)+1+2*F := by
  obtain ⟨⟨s,u⟩,mem,after⟩ := Finset.mem_biUnion.mp h
  obtain ⟨l,v,_⟩ := route C S n R j width init send mem
  have b := traceSize D v l.le
  obtain ⟨o,_,report⟩ := Finset.mem_biUnion.mp after
  cases e : ((C).send j s u).report o with
  | none => simp only [e,Finset.notMem_empty] at report
  | some q =>
    obtain ⟨w,z⟩ := q
    obtain ⟨hw,hz⟩ := send j s u o _ _ e
    simp only [e,Finset.mem_singleton,Prod.mk.injEq] at report
    obtain ⟨rfl,rfl,rfl⟩ := report

    omega

end General

variable (P : BitProtocol) (A : Program) (S : TwoPhaseCommitment.Schedule) (n : ℕ)
  (R : PublicStop.Rule) (j : ℕ) {B : ℕ} (D : Width R n B)

local notation "C" => interpreter.circuit P A n
include D

theorem tree_small {t : Transcript} {c : Message}
    (h : (t,c) ∈ tree C S n R j) :
    (record t).length + c.length ≤ quota A n j B :=
  tree_size C S n R j (F := (observer A).fuel n) List.length (Nat.zero_le _)
    (fun a b c o _ _ => send_lengths P A n a b c o) D h

theorem mask_small {t : Transcript} {m c : Message}
    (h : (t,m,c) ∈ masks C S n R j) :
    (record t).length + m.length + c.length ≤ quota A n j B :=
  mask_size C S n R j (F := (observer A).fuel n) List.length (Nat.zero_le _)
    (fun a b c o _ _ => send_lengths P A n a b c o) D h

end

end OwfCommit.ControllerBoundBounds
