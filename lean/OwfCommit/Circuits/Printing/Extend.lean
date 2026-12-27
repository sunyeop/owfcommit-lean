import OwfCommit.Circuits.Printing.FullReadout
import OwfCommit.Circuits.Printing.Broaden
import OwfCommit.Circuits.Printing.Widths

/-!
# Widened calls on a polynomial set of requests

For any fixed polynomial bound we construct *one* second gate list. It
works for all words in the indicated range. The word may already fill or
exceed the source circuit's port. Reports, selected branches, tests and
the channel discarding the outcomes all retain the reference system.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (limit)
open WordAlgorithmGrowth (Poly)
open ClassicalInteraction ProverInstruments
open CircuitContinuation (Equivalent)
open CompiledViews (withReference)
open NativeSenderOpening (readEffect)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
set_option maxRecDepth 3200

variable {q : ℕ → ℕ} {P : BitProtocol}

theorem common_bound (B : Box q) {U : ℕ → ℕ} (u : Poly id U) (r : Responses P U) :
    ∃ V, Poly id V ∧ Responses P V ∧ SizeBound B V := by
  obtain ⟨W,w,s⟩ := B.width_bound
  refine ⟨_,u.add w,?_,?_,?_,?_⟩
  · intro n coins t m
    exact (r n coins t m).trans (Nat.le_add_right ..)
  · intro n v
    exact (s.first n v).trans (Nat.le_add_left ..)
  · intro x h
    exact (s.out x h).trans (Nat.le_add_left ..)
  · intro x h m a e
    obtain ⟨hm,ha⟩ := s.report x h m a e
    exact ⟨hm.trans (Nat.le_add_left ..),ha.trans (Nat.le_add_left ..)⟩

namespace Box

structure Compares (B T : Box q) (L : ℕ → ℕ) : Prop where
  first : ∀ n (w : Message), w.length < L n → B.first n w = T.first n w
  aligned : ∀ n (w : Message), w.length < L n →
    Aligned (B.call (B.clip n w)) (T.call (T.clip n w))
      (B.out (B.clip n w)) (T.answer (T.clip n w))

theorem extend (B : Box q) {L : ℕ → ℕ} (p : Poly id L) :
    ∃ T : Box q, B.Compares T L := by
  obtain ⟨c,k,h⟩ := p
  obtain ⟨T,t⟩ := B.broaden c k
  have le (n : ℕ) : L n ≤ limit c k n :=
    (h n).trans (Nat.le_add_right ..)
  exact ⟨T,fun n w s => (t n w (s.trans_le (le n))).1.symm,
    fun n w s => (t n w (s.trans_le (le n))).2⟩

namespace Compares
variable {B T : Box q} {L : ℕ → ℕ} (H : B.Compares T L) (n : ℕ) (w : Message)
  (s : w.length < L n)
include H s

theorem run (ρ : State (2^q n)) :
    (B.fullMove (B.clip n w)).run ρ = (T.move (T.clip n w)).run ρ := by
  rw [fullMove_eq,move_eq]
  exact (H.aligned n w s).run ρ

theorem equivalent :
    Equivalent (B.fullMove (B.clip n w)) (T.move (T.clip n w)) := by
  rw [fullMove_eq,move_eq]
  exact (H.aligned n w s).equivalent

theorem trace (ρ : Operator (2^q n)) :
    (B.forget (B.clip n w)).apply ρ = (T.forget (T.clip n w)).apply ρ := by
  rw [forget_eq,forget_eq]
  exact (H.aligned n w s).trace ρ

theorem trace_joint (r : ℕ) (ρ : Operator (2^q n*r)) :
    (withReference (B.forget (B.clip n w)) r).apply ρ =
      (withReference (T.forget (T.clip n w)) r).apply ρ := by
  rw [forget_eq,forget_eq]
  exact (H.aligned n w s).trace_joint r ρ

theorem effect (b : Bool) :
    readEffect (B.fullTwo (B.clip n w)) b = readEffect (T.two (T.clip n w)) b := by
  rw [fullTwo_eq,two_eq]
  exact (H.aligned n w s).effect b

theorem test (b : Bool) {r : ℕ} (ρ : JointOperator (2^q n) r) :
    (B.fullTwo (B.clip n w)).branch b ρ = (T.two (T.clip n w)).branch b ρ := by
  rw [fullTwo_eq,two_eq]
  exact (H.aligned n w s).test b ρ

end Compares
end Box
end
end OwfCommit.PrintedCircuit.Static.Window
