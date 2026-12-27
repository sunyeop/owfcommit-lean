import OwfCommit.Opening.OpenedRecursion

/-! Normalized opened tape laws after removing each fixed public likelihood. -/
namespace OwfCommit.OpenedPosterior

open ClassicalInteraction InteractiveHashing NativeHonestTree NativeNodeHiding
open ThresholdParameters OpenedRecursion SourceHiding
open RecursiveHiding (thresholdAt)
open TwoPhaseCommitment (FirstTree)
open scoped Classical

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] OpenedRecursion.Tape

private theorem sum_seeded {X B : Type} [Fintype X] [Fintype B] [Nonempty B] (p : X → ℝ) :
    (∑ z : X × B, p z.1 / Fintype.card B) = ∑ x, p x := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

private theorem normalize_seeded {X B : Type} [Fintype X] [Fintype B] [Nonempty B] (p : X → ℝ)
    (z : X × B) :
    NativeNodeHiding.normalize (fun z : X × B => p z.1 / Fintype.card B) z =
      NativeNodeHiding.normalize p z.1 / Fintype.card B := by
  unfold NativeNodeHiding.normalize
  rw [sum_seeded]
  exact div_right_comm _ _ _

private theorem normalize_product {X : Type} [Fintype X] (factors : Fin 7 → X → ℝ) (c : ℝ)
    (positive : 0 < ∑ x : Fin 7 → X, c * ∏ i, factors i (x i)) (z : Fin 7 → X) :
    NativeNodeHiding.normalize (fun x : Fin 7 → X => c * ∏ i, factors i (x i)) z =
      ∏ i, NativeNodeHiding.normalize (factors i) (z i) := by
  unfold NativeNodeHiding.normalize
  rw [← Finset.mul_sum, ← Fintype.prod_sum] at positive ⊢
  rw [Finset.prod_div_distrib, mul_div_mul_left _ _ (left_ne_zero_of_mul positive.ne')]

variable {n d : ℕ} {f : Bits n → Bits d}
variable (A : TreeThresholds f (depth n)) (roots : ℕ) (normal : output n 0 < n)

/-- Every source preimage is uniform on its original fiber. Each internal
and source phase-two seed is uniform, independent of all those preimages
and every other phase-two seed. -/
def fiberPrior : {l : ℕ} → Opening A roots normal l → Tape A roots normal l → ℝ
  | _, .leaf y _ => fun x => uniformOn (sourceFiber f y) x.1 / Fintype.card (Bits (source A roots normal true).seedWidth)
  | l+1, .parent ch _ => fun x => (∏ i, fiberPrior (ch i) (x.1 i)) /
      Fintype.card (Bits (internal n l (thresholdAt A l) true).seedWidth)

/-- Different witnesses to the same public image tree yield the same
independent posterior, irrespective of how their first likelihoods were recorded. -/
theorem fiberPrior_eq_of_disclosed {l : ℕ} (u v : Opening A roots normal l) (pub : FirstTree)
    (hu : u.imagesAgree A roots normal pub) (hv : v.imagesAgree A roots normal pub) :
    fiberPrior A roots normal u = fiberPrior A roots normal v := by
  induction u generalizing pub with
  | leaf y node =>
    cases v with
    | leaf z other =>
      cases pub with
      | parent => exact False.elim hu
      | leaf record word =>
        have left : word = pad (inputWidth n d) y := hu
        have right : word = pad (inputWidth n d) z := hv
        have words := congrArg (decodeBits (inputWidth n d)) (left.symm.trans right)
        have same := (decodeBits_pad (Nat.le_max_right n d) y).symm.trans
          (words.trans (decodeBits_pad (Nat.le_max_right n d) z))
        have image_eq := (paddedValue n d).injective (Option.some.inj same)
        subst z
        rfl
  | @parent l a lhs ih =>
    cases v with
    | parent b rhs =>
      cases pub with
      | leaf => exact False.elim hu
      | parent record ar children =>
        obtain ⟨same,left⟩ := hu
        subst ar
        obtain ⟨_,right⟩ := hv
        funext x
        unfold fiberPrior
        apply congrArg (fun p : ℝ => p / Fintype.card (Bits (internal n l (thresholdAt A l) true).seedWidth))
        exact Finset.prod_congr rfl fun i _ => congrFun (ih i (b i) (children i) (left i) (right i)) (x.1 i)

variable {messages : Finset Message} (Q : ReplyPolicy messages)

/-- Fixing a compatible first opening cancels the receiver's likelihood and
the recorded first-seed probabilities. This is the unrestricted posterior
before applying the disclosed second-cover membership. -/
theorem normalize_opened {l : ℕ} (o : Opening A roots normal l)
    (positive : 0 < ∑ x, opened A roots normal Q o x) :
    NativeNodeHiding.normalize (opened A roots normal Q o) = fiberPrior A roots normal o := by
  induction o with
  | leaf y node =>
    let W := leafWeight A roots normal Q y node
    let B := Bits (source A roots normal true).seedWidth
    change 0 < ∑ x : Bits n × B, W x.1 / Fintype.card B at positive
    erw [sum_seeded] at positive
    funext x
    change NativeNodeHiding.normalize (fun z : Bits n × B => W z.1 / Fintype.card B) x =
      uniformOn (sourceFiber f y) x.1 / Fintype.card B
    rw [normalize_seeded, leaf_posterior A roots normal Q y node positive]
  | @parent l ch node ih =>
    let B := Bits (internal n l (thresholdAt A l) true).seedWidth
    let W := parentWeight A roots normal Q ch node
    change 0 < ∑ x : (Fin 7 → Tape A roots normal l) × B, W x.1 / Fintype.card B at positive
    have posW : 0 < ∑ y, W y := (sum_seeded (B := B) W) ▸ positive
    let c := if (internal n l (thresholdAt A l) false).localRun
          (NativeTargetHash.pack (fun i => (ch i).index A roots normal)) node.seed (exchanges 0 node.wire) = .complete node.wire ∧
        privateIndex (m := (internal n l (thresholdAt A l) false).challenges)
          ((internal n l (thresholdAt A l) false).label
            (NativeTargetHash.pack (fun i => (ch i).index A roots normal)) node.seed) = node.index
      then wireMass Q node.preceding (exchanges 0 node.wire) /
        Fintype.card (Bits (internal n l (thresholdAt A l) false).seedWidth)
      else 0
    have factors (z : Fin 7 → Tape A roots normal l) :
        NativeNodeHiding.normalize W z = ∏ i, NativeNodeHiding.normalize (opened A roots normal Q (ch i)) (z i) :=
      normalize_product (fun i => opened A roots normal Q (ch i)) c posW z
    funext x
    change NativeNodeHiding.normalize (fun z : (Fin 7 → Tape A roots normal l) × B => W z.1 / Fintype.card B) x =
      (∏ i, fiberPrior A roots normal (ch i) (x.1 i)) / Fintype.card B
    rw [normalize_seeded, factors]
    apply congrArg (fun p : ℝ => p / Fintype.card B)
    exact Finset.prod_congr rfl (fun i _ => congrFun (ih i (child_positive A roots normal Q ch node positive i)) (x.1 i))

/-- The root continuation produced from the typed first openings uses the
independent fiber/seed prior at each child. -/
theorem localRun_tapes {input : ℕ} (P : RootSchedule A normal input) {secondMessages : Finset Message}
    (continuation : ReplyPolicy secondMessages) (start : Transcript) (pattern : Fin (input+1) → Bool)
    (positive : ∀ i, 0 < ∑ x, opened A (input+1) normal Q (P.children i).opening x)
    (marks : ∀ i, pattern i = true → (P.children i).opening.selected A (input+1) normal = true)
    (i : Fin (input+1)) :
    (RootSchedule.localRun Q P continuation start pattern positive marks).tapes i =
      fiberPrior A (input+1) normal (P.children i).opening :=
  normalize_opened A (input+1) normal Q (P.children i).opening (positive i)

end
end OwfCommit.OpenedPosterior
