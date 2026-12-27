import OwfCommit.Circuits.Transcript.Mask
import OwfCommit.Circuits.Transcript.QuerySize

/-!
# Exact requirements for generating a physical mask

Given a computed query, the repetition index is already available.
The unary security parameter requires a polynomial bound. Conversely,
even an all-zero physical mask reveals its full width, hence permits
recovery of the slot capacity by exact division.
-/
namespace OwfCommit.TranscriptCircuit

open TranscriptBridge.Terminal (Writer)
open AdaptiveVerifierQuery (Query)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmMul (power)
open WordAlgorithmSub (minus)
open WordAlgorithmSum (floor numEq)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option maxRecDepth 2600

variable {X : Type} {r B : X → ℕ} {u : X → Message} {Q : X → Query}

private theorem packet (Z : Computes r u (fun x => (Q x).encode)) :
    Computes r u (fun x => (Q x).encode ++ []) :=
  Z.output fun _ => (List.append_nil _).symm

theorem query_mask_width_iff (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode)) :
    Computes r u (digits fun x => ((Q x).round.n+1)^2*(B x+2)) ↔
      Poly r (fun x => (Q x).round.n) ∧ Computes r u (digits B) := by
  constructor
  · intro width
    have bound : Poly r (fun x => (Q x).round.n) := by
      apply (size F width).mono
      intro x
      rw [pow_two]
      exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have N := query_n F (packet Z) bound
    have slots := power F (plus F N (number F 1)) 2
    refine ⟨bound,numEq (minus F (floor F width slots) (number F 2)) ?_⟩
    intro x
    rw [Nat.mul_comm, Nat.mul_div_cancel _ (by positivity), Nat.add_sub_cancel]
  · rintro ⟨bound,D⟩
    exact mask_width_computes F (query_n F (packet Z) bound) D

theorem mask_iff (W : Writer) (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode)) :
    Computes r u (fun x => List.ofFn
      (mask W (B x) (Q x).round.n (Q x).round.i (Q x).encode)) ↔
      Poly r (fun x => (Q x).round.n) ∧ Computes r u (digits B) := by
  constructor
  · intro make
    exact (query_mask_width_iff F Z).mp (HonestImplementationBits.width F make)
  · rintro ⟨bound,D⟩
    exact mask_computes W F (query_n F (packet Z) bound) (query_i F (packet Z)) Z D

theorem terminal_mask_iff (W : Writer) (F : Fits r u)
    (Z : Computes r u (fun x => (Q x).encode)) :
    Computes r u (fun x => List.ofFn (terminalMask W (B x) (Q x))) ↔
      Poly r (fun x => (Q x).round.n) ∧ Computes r u (digits B) := by
  constructor
  · intro make
    exact (query_mask_width_iff F Z).mp (HonestImplementationBits.width F make)
  · rintro ⟨bound,D⟩
    exact terminal_mask_computes W F (query_n F (packet Z) bound) (query_i F (packet Z)) Z D

end OwfCommit.TranscriptCircuit
