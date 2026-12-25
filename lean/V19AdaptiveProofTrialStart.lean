import V19AdaptiveProofTrial
import V19FlowProofExtend

/-! Retain both work registers in the trial plan. Their nested blank
embedding has the same coordinates as one concatenated blank suffix. -/
namespace OwfCommit.V19AdaptiveProofTrialStart

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19FlowProofPlan (Plan)
open V19FreshProofFine (fine)
open V19CoherentProofPad (port zeros)
open V19MotionProof (Exact)
open V19ResponderProofData (Serves)
open V19AdaptiveProofTrialData (Device Built Tagged)
open V19SlotProofValid (start)
open V19FlowProofExtend (start_map port_zero)
open V19BridgeProofPad (position)
open V19CHVStartupWirePadding (pairBasis pairBasis_apply)
open V19CanonicalFlagCoordinates (basis_append_val)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

theorem same_address {p d : ℕ} (dim : 2^p = d) (j g : ℕ) (x : Fin d) :
    (start dim j g x).val = (port dim (zeros (j+2+(g+2))) x).val := by
  subst d
  rw [start_map,port_zero]
  simp only [Function.Embedding.trans_apply,position,Function.Embedding.coeFn_mk,pairBasis_apply,
    basis_append_val,Equiv.apply_symm_apply,Fin.val_zero,Nat.add_zero,pow_add,Nat.mul_assoc]

variable {Y : Type} {r p c k t q j g : Y → ℕ} {u : Y → Word} {X : Y → Type}

theorem general {m : Y → ℕ}
    (entry : ∀ i d, 2^p i = d → (Fin d ↪ Fin (m i)))
    (width : m = fun i => 2^(p i+c i))
    (address : ∀ i d (e : 2^p i = d) x, (entry i d e x).val =
      (port e (zeros (c i)) x).val)
    (P : ∀ i, Plan (X i) (m i) (k i)) (code : ∀ i, X i → Bits (q i))
    (input : Fits r u) (R : Computes r u (digits r))
    (L : Computes r u (digits p)) (C : Computes r u (digits c))
    (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (Q : Computes r u (digits q)) (fit : ∀ i, q i ≤ k i)
    (bounds : ∀ i, V19FlowProofPlan.Bounded (P i) (t i))
    (S : Serves r u P t (fun i y => List.ofFn (code i y))) :
    ∃ D : ∀ i, Device (p i) (q i), Built r u D ∧
      ∀ i {d} [Fintype (X i)] (dim : 2^p i = d) (I : Instrument (X i) d)
        (ok : Exact (entry i d dim) (P i) (t i) I),
          Tagged (D i) dim (fine (P i) (entry i d dim) (t i) I ok) (code i) := by
  subst m
  have eq : entry = fun i d e => port e (zeros (c i)) := by
    funext i d e
    exact Function.Embedding.ext fun x => Fin.ext (address i d e x)
  subst entry
  exact V19AdaptiveProofTrial.compile P code input R L C K T Q fit bounds S

theorem compile (P : ∀ i, Plan (X i) (2^(p i+j i+2+(g i+2))) (k i)) (code : ∀ i, X i → Bits (q i))
    (input : Fits r u) (R : Computes r u (digits r))
    (L : Computes r u (digits p)) (J : Computes r u (digits j))
    (G : Computes r u (digits g))
    (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (Q : Computes r u (digits q)) (fit : ∀ i, q i ≤ k i)
    (bounds : ∀ i, V19FlowProofPlan.Bounded (P i) (t i))
    (S : Serves r u P t (fun i y => List.ofFn (code i y))) :
    ∃ D : ∀ i, Device (p i) (q i), Built r u D ∧
      ∀ i {d} [Fintype (X i)] (dim : 2^p i = d) (I : Instrument (X i) d)
        (ok : Exact (start dim (j i) (g i)) (P i) (t i) I),
          Tagged (D i) dim (fine (P i) (start dim (j i) (g i)) (t i) I ok) (code i) := by
  have C := plus input (plus input J (number input 2)) (plus input G (number input 2))
  exact general (p := p) (c := fun i => j i+2+(g i+2))
    (m := fun i => 2^(p i+j i+2+(g i+2))) (fun i _ e => start e (j i) (g i))
    (by funext i; simp only [Nat.add_assoc])
    (fun i _ e => same_address e (j i) (g i)) P code input R L C K T Q fit bounds S

end
end OwfCommit.V19AdaptiveProofTrialStart
