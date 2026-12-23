import V19RootReplay

/-! Root extraction after a complete first opening, with the original
probability of each surviving prefix. -/
namespace OwfCommit.V19PrefixHiding

open ClassicalInteraction InteractiveHashing NativeHonestTree
open NativePhaseHiding NativeRootHiding SeededTreeHiding
open SharedHiding TwoPhaseCommitment TwoPhaseReplay V19Parameters
open scoped BigOperators Classical

noncomputable section

private theorem groupWeight {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℝ) (label : A → B) (keep : Finset B) :
    (∑ a, if label a ∈ keep then p a else 0) =
      ∑ b ∈ keep, ∑ a, if label a = b then p a else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq]

private def mixture {Θ V : Type} [Fintype Θ] [Fintype V] {k : ℕ}
    (w : Θ → ℝ) (law : Θ → V × Bits k → ℝ) (z : V × Bits k) : ℝ :=
  ∑ t, w t * law t z

private theorem mixture_tv {Θ V : Type} [Fintype Θ] [Fintype V] {k : ℕ}
    (w : Θ → ℝ) (hw : ∀ t, 0 ≤ w t) (law : Θ → V × Bits k → ℝ) :
    MaskHiding.totalVariation (mixture w law) (Root.replace (mixture w law)) ≤
      ∑ t, w t * MaskHiding.totalVariation (law t) (Root.replace (law t)) := by
  have h : Root.replace (mixture w law) = mixture w (fun t => Root.replace (law t)) := by
    funext z
    unfold Root.replace mixture
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [Finset.mul_sum, Finset.sum_div, mul_div_assoc]
  rw [h]
  unfold MaskHiding.totalVariation mixture
  simp only [← Finset.sum_sub_distrib, ← mul_sub, ← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs (fun t => w t * (law t a - Root.replace (law t) a)) _).trans_eq
      (Finset.sum_congr rfl fun t _ => by rw [abs_mul, abs_of_nonneg (hw t)])

private theorem tv_le_mass {V : Type} [Fintype V] {k : ℕ} (law : V × Bits k → ℝ)
    (hn : ∀ a, 0 ≤ law a) :
    MaskHiding.totalVariation law (Root.replace law) ≤ ∑ a, law a := by
  have hn' (a : V × Bits k) : 0 ≤ Root.replace law a :=
    div_nonneg (Finset.sum_nonneg fun d _ => hn (a.1,d)) (Nat.cast_nonneg _)
  have mass : (∑ a, Root.replace law a) = ∑ a, law a := by
    simp only [Fintype.sum_prod_type, Root.replace, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun c _ => mul_div_cancel₀ _ (by positivity)
  unfold MaskHiding.totalVariation
  calc
    _ ≤ (∑ a, (law a + Root.replace law a)) / 2 := by
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => by
        simpa [sub_eq_add_neg, abs_of_nonneg (hn a), abs_of_nonneg (hn' a)] using
          abs_add_le (law a) (-Root.replace law a)) (by norm_num)
    _ = _ := by rw [Finset.sum_add_distrib, mass]; ring

/-- A surviving prefix can retain less than its original pattern's mass.
The discarded probability is never renormalized. -/
theorem weightedHiding {Θ V : Type} [Fintype Θ] [Fintype V] {N k : ℕ}
    (hN : 0 < N) (p : ℝ) (r : Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hr : 1 - p + δ ≤ (r : ℝ))
    (w : Θ → ℝ) (pattern : Θ → Fin N → Bool)
    (hw : ∀ t, 0 ≤ w t)
    (survives : ∀ b, (∑ t, if pattern t = b then w t else 0) ≤ patternWeight r b)
    (law : Θ → V × Bits k → ℝ) (fallback : V → ℝ)
    (localMass : ∀ t, MaskHiding.totalVariation (law t) (Root.replace (law t)) ≤ 1)
    (localGood : ∀ t, secondThreshold N p δ ≤ successes (pattern t) →
      MaskHiding.totalVariation (law t) (Root.replace (law t)) ≤ entropyError N) :
    let out := fun z => mixture w law z + fallback z.1 / Fintype.card (Bits k)
    MaskHiding.totalVariation out (Root.replace out) ≤ badError N δ + entropyError N := by
  classical
  let bad := fun b : Fin N → Bool => successes b < secondThreshold N p δ
  let badSet := Finset.univ.filter bad
  have total : (∑ t, w t) ≤ 1 := calc
    _ = ∑ b : Fin N → Bool, ∑ t, if pattern t = b then w t else 0 := by
      simpa using groupWeight w pattern (Finset.univ : Finset (Fin N → Bool))
    _ ≤ ∑ b, patternWeight r b := Finset.sum_le_sum fun b _ => survives b
    _ = 1 := by simpa using patternWeight_sum r (Finset.univ : Finset (Fin N → Bool))
  have badMass : (∑ t, if bad (pattern t) then w t else 0) ≤ badError N δ := calc
    _ = ∑ b ∈ badSet, ∑ t, if pattern t = b then w t else 0 := by
      simpa [badSet] using groupWeight w pattern badSet
    _ ≤ ∑ b ∈ badSet, patternWeight r b := Finset.sum_le_sum fun b _ => survives b
    _ ≤ _ := by
      rw [patternWeight_sum]
      simpa [badSet, bad] using second_bad hN p r hδ hr
  have err : 0 ≤ entropyError N := by unfold entropyError; positivity
  have averaged := mixture_tv w hw law
  dsimp only
  let K := fun a v : V => if a = v then (1 : ℝ) else 0
  have hK a v : 0 ≤ K a v := by simp [K]; split <;> norm_num
  have hm a : (∑ v, K a v) ≤ 1 := by simp [K]
  have hpush : viewPush K (mixture w law) = mixture w law := by
    funext z
    simp [viewPush, K, mul_ite]
  have h := transported K hK hm (mixture w law) fallback
  dsimp only at h
  rw [hpush] at h
  refine h.trans (averaged.trans ?_)
  calc
    _ ≤ ∑ t, ((if bad (pattern t) then w t else 0) + w t * entropyError N) := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : bad (pattern t)
      · rw [ite_eq_left ht]
        calc
          _ ≤ w t := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (localMass t) (hw t)
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (hw t) err)
      · rw [ite_eq_right ht, zero_add]
        exact mul_le_mul_of_nonneg_left (localGood t (Nat.le_of_not_gt ht)) (hw t)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add badMass (by simpa using mul_le_mul_of_nonneg_right total err)

variable {n d₀ : ℕ} {f₀ : Bits n → Bits d₀}
  {input r₁ r₂ sender receiver : ℕ} {H : HonestOpening.Primitives}
  {messages : Finset Message} (Q : ReplyPolicy messages)

/-- The already measured first prefix specifies the adaptive continuation.
The tape laws describe the remaining child runs at that checkpoint. -/
structure Local (pattern : Fin (input+1) → Bool) where
  X : Type
  M : Type
  [xFinite : Fintype X]
  [mFinite : Fintype M]
  [mNonempty : Nonempty M]
  tapes : Fin (input+1) → X → ℝ
  nonneg : ∀ i x, 0 ≤ tapes i x
  mass : ∀ i, (∑ x, tapes i x) ≤ 1
  child : Fin (input+1) → InterleavedHiding.Protocol X (Bits (k n)) M
  run : InterleavedHiding.Run child
  legal : run.valid
  trace : run.Path → Transcript
  selected : ∀ i, pattern i = true → ∀ g, (child i).Attains (tapes i) g →
    g ≤ NativeNodeHiding.weakRate (k n)

attribute [instance] Local.xFinite Local.mFinite Local.mNonempty

def spec (A : TreeThresholds f₀ (depth n)) (input : ℕ) : NodeSpec :=
  V19RootReplay.phaseSpec (N := input+1) (Nat.zero_lt_succ _) A true

abbrev Local.View (A : TreeThresholds f₀ (depth n)) {b : Fin (input+1) → Bool}
    (L : Local (n := n) b) := L.run.Path × PublicTranscript (spec A input).challenges (input+1)

def Local.law (A : TreeThresholds f₀ (depth n)) (prior : Transcript)
    {b : Fin (input+1) → Bool} (L : Local (n := n) b) :
    L.View A × Bits (input+1) → ℝ :=
  rootLaw L.run L.tapes
    (V19RootReplay.hash (Nat.zero_lt_succ _) A true)
    (NativeNodeHiding.encoding (spec A input))
    (fun path => policyReceiver Q _ (input+1) 0 (prior ++ L.trace path) 1)

theorem Local.good (A : TreeThresholds f₀ (depth n)) (width : k n ≤ input+1)
    (prior : Transcript) {b : Fin (input+1) → Bool} (L : Local (n := n) b)
    (hb : secondThreshold (input+1) (V19RootReplay.firstCoin A) delta ≤ successes b) :
    MaskHiding.totalVariation (L.law Q A prior) (Root.replace (L.law Q A prior)) ≤
      entropyError (input+1) := by
  apply good_rootLaw L.run L.legal L.tapes _ (V19RootReplay.universal _ A true) _
    _ (fun path => policyReceiver_valid Q _ (input+1) 0 (prior ++ L.trace path) 1 (by norm_num)) b hb
  · exact second_slack width (V19RootReplay.firstCovered A)
      (V19RootReplay.firstCoin A).2.2 (V19RootReplay.entropy n)
  · intro i g hg
    by_cases hi : b i = true
    · simpa [childBudget, hi, NativeNodeHiding.weakRate] using L.selected i hi g hg
    · simpa [childBudget, hi] using (score_le_mass hg (L.nonneg i)).trans (L.mass i)

theorem Local.subdistribution (A : TreeThresholds f₀ (depth n)) (prior : Transcript)
    {b : Fin (input+1) → Bool} (L : Local (n := n) b) :
    (∀ a, 0 ≤ L.law Q A prior a) ∧ (∑ a, L.law Q A prior a) ≤ 1 := by
  let hash := V19RootReplay.hash (Nat.zero_lt_succ (n := input)) A true
  let enc := NativeNodeHiding.encoding (spec A input)
  let R := fun path : L.run.Path => policyReceiver Q (spec A input).challenges (input+1)
    0 (prior ++ L.trace path) 1
  let pre := fun z : L.run.Path × Bits (input+1+(spec A input).challenges) =>
    label hash (L.run.joint L.tapes z.1) (enc.symm z.2)
  have hR path : Root.valid (R path) :=
    policyReceiver_valid Q _ (input+1) 0 (prior ++ L.trace path) 1 (by norm_num)
  have hpre z : 0 ≤ pre z := by
    unfold pre label InterleavedHiding.push
    apply div_nonneg _ (Nat.cast_nonneg _)
    refine Finset.sum_nonneg fun c _ => ?_
    split
    · exact joint_nonneg L.run L.tapes L.nonneg z.1 c
    · exact le_rfl
  have hpos a : 0 ≤ Root.output R pre a :=
    mul_nonneg (Root.weight_nonneg _ (hR a.1.1) _) (hpre _)
  refine ⟨hpos, ?_⟩
  have hzero : Root.output R (fun _ => 0) = fun _ => 0 := by
    funext a
    simp [Root.output]
  have hcontract := Root.output_contracts R hR pre (fun _ => 0)
  rw [hzero] at hcontract
  simp only [MaskHiding.totalVariation, sub_zero, abs_of_nonneg (hpos _),
    abs_of_nonneg (hpre _)] at hcontract
  have hsum : (∑ z, pre z) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hLabel (path : L.run.Path) :
        (∑ y, pre (path,y)) = ∑ z, L.run.joint L.tapes path z :=
      (enc.symm.sum_comp (label hash (L.run.joint L.tapes path))).trans (sum_label _ _)
    simp_rw [hLabel]
    exact (joint_mass L.run L.legal L.tapes L.nonneg).trans
      (Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun x _ => L.nonneg i x)
        (fun i _ => L.mass i))
  change (∑ a, Root.output R pre a) ≤ 1
  linarith

section Measured

variable (S : CopySetup H input) (T : TreeCode H input r₁ r₂ sender receiver)

abbrev FirstPath (messages : Finset Message) (r₁ : ℕ) :=
  ReplyPath (↥messages) r₁ × (↥messages × ↥messages × ↥messages)

abbrev Raw := Bits (S.senderCoins sender) × FirstPath messages r₁

/-- Run the actual first-round path, key exchange, branch bit and opening
acknowledgment. Keep the prefix and its survival weight. -/
def firstCheckpoint (a : Raw S (messages := messages) (r₁ := r₁) (sender := sender)) : Transcript × ℝ :=
  let s := a.1
  let first := weightedPrefix Q (T.firstSend (S.senderTreeTape s)) r₁ [] a.2.1
  let key := a.2.2.1
  let br := a.2.2.2.1
  let ack := a.2.2.2.2
  let σ := S.sigma s
  let masked := maskWire T σ (S.senderTreeTape s) first.1
  let p₁ := first.1 ++ [(masked,key.val)]
  let hash := hashWire S σ key.val
  let p₂ := p₁ ++ [(hash,br.val)]
  let opening := List.ofFn σ ++ T.firstOpen (S.senderTreeTape s) first.1
  let p := p₂ ++ [(opening,ack.val)]
  (p, if choice S key.val br.val = some true ∧ (S.recordedFirst T p).isSome then
    first.2 * (Q.transition first.1 masked (some key) *
      (Q.transition p₁ hash (some br) * Q.transition p₂ opening (some ack)))
    else 0)

theorem firstCheckpoint_nonneg (a : Raw S (messages := messages) (r₁ := r₁) (sender := sender)) :
    0 ≤ (firstCheckpoint Q S T a).2 := by
  unfold firstCheckpoint
  dsimp only
  split
  · exact mul_nonneg (weightedPrefix_nonneg Q _ _ _ _)
      (mul_nonneg (Q.nonneg _ _ _) (mul_nonneg (Q.nonneg _ _ _) (Q.nonneg _ _ _)))
  · exact le_rfl

private theorem transition_survives (p : Transcript) (m : Message) :
    (∑ a : ↥messages, Q.transition p m (some a)) ≤ 1 := by
  have h := Q.total p m
  rw [Fintype.sum_option] at h
  linarith [Q.nonneg p m none]

private theorem play_survives (send : Transcript → Message) (rounds : ℕ) (t : Transcript) :
    play Q send (fun _ _ => 0) rounds (fun _ => 1) t ≤ 1 := by
  induction rounds generalizing t with
  | zero => exact le_rfl
  | succ r ih =>
    rw [play, Fintype.sum_option]
    simp only [mul_zero, zero_add]
    refine (Finset.sum_le_sum fun a _ => ?_).trans (transition_survives Q t (send t))
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (ih _) (Q.nonneg t (send t) (some a)))

theorem firstCheckpoint_survives (s : Bits (S.senderCoins sender)) :
    (∑ a : FirstPath messages r₁, (firstCheckpoint Q S T (s,a)).2) ≤ 1 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a : ReplyPath (↥messages) r₁,
        (weightedPrefix Q (T.firstSend (S.senderTreeTape s)) r₁ [] a).2 := by
      apply Finset.sum_le_sum
      intro a _
      let first := weightedPrefix Q (T.firstSend (S.senderTreeTape s)) r₁ [] a
      let masked := maskWire T (S.sigma s) (S.senderTreeTape s) first.1
      let p₁ := fun key : ↥messages => first.1 ++ [(masked,key.val)]
      let hash := fun key : ↥messages => hashWire S (S.sigma s) key.val
      let p₂ := fun key br : ↥messages => p₁ key ++ [(hash key,br.val)]
      let opening := List.ofFn (S.sigma s) ++ T.firstOpen (S.senderTreeTape s) first.1
      have hfirst : 0 ≤ first.2 := weightedPrefix_nonneg Q _ _ _ _
      calc
        _ ≤ ∑ key : ↥messages, ∑ br : ↥messages, ∑ ack : ↥messages,
            first.2 * (Q.transition first.1 masked (some key) *
              (Q.transition (p₁ key) (hash key) (some br) *
                Q.transition (p₂ key br) opening (some ack))) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_le_sum
          intro key _
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun br _ => Finset.sum_le_sum fun ack _ => ?_
          unfold firstCheckpoint
          dsimp only
          split
          · exact le_rfl
          · exact mul_nonneg hfirst (mul_nonneg (Q.nonneg _ _ _)
              (mul_nonneg (Q.nonneg _ _ _) (Q.nonneg _ _ _)))
        _ ≤ _ := by
          simp only [← Finset.mul_sum]
          have hkey key : (∑ br : ↥messages, Q.transition (p₁ key) (hash key) (some br) *
              ∑ ack : ↥messages, Q.transition (p₂ key br) opening (some ack)) ≤ 1 := by
            refine (Finset.sum_le_sum fun br _ => ?_).trans
              (transition_survives Q (p₁ key) (hash key))
            simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (transition_survives Q (p₂ key br) opening) (Q.nonneg _ _ _)
          have h := (Finset.sum_le_sum fun key (_ : key ∈ Finset.univ) => by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (hkey key) (Q.nonneg first.1 masked (some key))).trans
                (transition_survives Q first.1 masked)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h hfirst
    _ = play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁ (fun _ => 1) [] := by
      rw [play_weightedPrefix]
      simp only [mul_one]
    _ ≤ _ := play_survives Q _ _ _

variable {Θ : Type} [Fintype Θ]

def measuredWeight (classify : Raw S (messages := messages) (r₁ := r₁) (sender := sender) → Θ)
    (t : Θ) : ℝ :=
  mean fun s : Bits (S.senderCoins sender) =>
    ∑ a : FirstPath messages r₁,
      if classify (s,a) = t then (firstCheckpoint Q S T (s,a)).2 else 0

omit [Fintype Θ] in
theorem measuredWeight_nonneg (classify : Raw S (messages := messages) (r₁ := r₁)
    (sender := sender) → Θ) (t : Θ) :
    0 ≤ measuredWeight Q S T classify t := by
  unfold measuredWeight mean
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => ?_)
  split
  · exact firstCheckpoint_nonneg Q S T _
  · exact le_rfl

/-- Discarding an abort or invalid branch can only reduce its original
membership-pattern mass. The initial tape sampler supplies that mass. -/
theorem survives (classify : Raw S (messages := messages) (r₁ := r₁) (sender := sender) → Θ)
    (pattern : Θ → Fin (input+1) → Bool) (readPattern : Bits (S.senderCoins sender) → Fin (input+1) → Bool)
    (coin : Set.Icc (0 : ℝ) 1)
    (recognize : ∀ a, 0 < (firstCheckpoint Q S T a).2 →
      pattern (classify a) = readPattern a.1)
    (iid : ∀ b, mean (fun s => if readPattern s = b then (1 : ℝ) else 0) = patternWeight coin b)
    (b : Fin (input+1) → Bool) :
    (∑ t, if pattern t = b then measuredWeight Q S T classify t else 0) ≤ patternWeight coin b := by
  classical
  have h (s : Bits (S.senderCoins sender)) (a : FirstPath messages r₁) :
      (∑ t, if pattern t = b then
          (if classify (s,a) = t then (firstCheckpoint Q S T (s,a)).2 else 0) else 0) =
        if readPattern s = b then (firstCheckpoint Q S T (s,a)).2 else 0 := by
    rw [Finset.sum_eq_single (classify (s,a))]
    · by_cases hw : 0 < (firstCheckpoint Q S T (s,a)).2
      · simp [recognize (s,a) hw]
      · have hz := le_antisymm (le_of_not_gt hw) (firstCheckpoint_nonneg Q S T (s,a))
        simp [hz]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  let W := (Fintype.card (Bits (S.senderCoins sender)) : ℝ)⁻¹
  have pull (t : Θ) :
      (if pattern t = b then measuredWeight Q S T classify t else 0) =
        W * ∑ s : Bits (S.senderCoins sender), ∑ a : FirstPath messages r₁,
          if pattern t = b then (if classify (s,a) = t then (firstCheckpoint Q S T (s,a)).2 else 0)
          else 0 := by
    by_cases ht : pattern t = b <;> simp [ht, measuredWeight, mean, W]
  have reindex :
      (∑ t, if pattern t = b then measuredWeight Q S T classify t else 0) =
        mean fun s : Bits (S.senderCoins sender) =>
          ∑ a : FirstPath messages r₁,
            if readPattern s = b then (firstCheckpoint Q S T (s,a)).2 else 0 := by
    simp only [pull, mean, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => h s a
  rw [reindex, ← iid b, mean, mean]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : readPattern s = b
  · simpa [hs] using firstCheckpoint_survives Q S T s
  · simp [hs]

/-- The original contribution of one first-phase tape and reply path at a
particular physical second transcript and private index. -/
def secondBlock (a : Raw S (messages := messages) (r₁ := r₁) (sender := sender))
    (z : ↥(SecondViews S T Q) × Bits (input+1)) : ℝ :=
  ∑ q : ReplyPath (↥messages) r₂,
    let path : SecondPath messages r₁ r₂ := (a.2.1,a.2.2,q)
    let run := checkpoint S T Q a.1 path
    if run.index = some z.2 ∧ secondView S T Q a.1 path = z.1 then run.weight else 0

theorem secondBlock_zero (a : Raw S (messages := messages) (r₁ := r₁) (sender := sender))
    (hzero : (firstCheckpoint Q S T a).2 = 0)
    (z : ↥(SecondViews S T Q) × Bits (input+1)) :
    secondBlock Q S T a z = 0 := by
  unfold secondBlock
  apply Finset.sum_eq_zero
  intro q _
  dsimp only
  split
  · rename_i hz
    have valid : (S.recordedFirst T (firstCheckpoint Q S T a).1).isSome = true := by
      obtain ⟨hi,_⟩ := hz
      change ((S.recordedFirst T (firstCheckpoint Q S T a).1).map _) = some _ at hi
      cases h : S.recordedFirst T (firstCheckpoint Q S T a).1 <;> simp_all
    by_cases live : choice S a.2.2.1.val a.2.2.2.1.val = some true
    · simp only [firstCheckpoint] at valid
      simp only [firstCheckpoint, live, true_and, valid, ↓reduceIte, ← mul_assoc] at hzero
      simp only [checkpoint, live, ↓reduceIte, ← mul_assoc, hzero, zero_mul]
    · simp [checkpoint, live]
  · rfl

def measuredBlock (classify : Raw S (messages := messages) (r₁ := r₁)
    (sender := sender) → Θ) (t : Θ) (z : ↥(SecondViews S T Q) × Bits (input+1)) : ℝ :=
  mean fun s : Bits (S.senderCoins sender) =>
    ∑ a : FirstPath messages r₁,
      if classify (s,a) = t then secondBlock Q S T (s,a) z else 0

omit [Fintype Θ] in
theorem measuredBlock_zero (classify : Raw S (messages := messages) (r₁ := r₁)
    (sender := sender) → Θ) (t : Θ) (zero : measuredWeight Q S T classify t = 0)
    (z : ↥(SecondViews S T Q) × Bits (input+1)) :
    measuredBlock Q S T classify t z = 0 := by
  let p (s : Bits (S.senderCoins sender)) (a : FirstPath messages r₁) :=
    if classify (s,a) = t then (firstCheckpoint Q S T (s,a)).2 else 0
  have hp s a : 0 ≤ p s a := by
    unfold p
    split
    · exact firstCheckpoint_nonneg Q S T _
    · exact le_rfl
  change (Fintype.card (Bits (S.senderCoins sender)) : ℝ)⁻¹ * (∑ s, ∑ a, p s a) = 0
    at zero
  have hq : (∑ s, ∑ a, p s a) = 0 := by
    rcases mul_eq_zero.mp zero with h | h
    · exact False.elim ((by positivity : 0 < (Fintype.card (Bits (S.senderCoins sender)) : ℝ)⁻¹).ne' h)
    · exact h
  have point s a : p s a = 0 := by
    apply le_antisymm _ (hp s a)
    calc
      _ ≤ ∑ b, p s b := Finset.single_le_sum (fun b _ => hp s b) (Finset.mem_univ a)
      _ ≤ ∑ u, ∑ b, p u b := Finset.single_le_sum (fun u _ =>
        Finset.sum_nonneg fun b _ => hp u b) (Finset.mem_univ s)
      _ = 0 := hq
  unfold measuredBlock mean
  suffices h : (∑ s : Bits (S.senderCoins sender), ∑ a : FirstPath messages r₁,
      if classify (s,a) = t then secondBlock Q S T (s,a) z else 0) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
  by_cases h : classify (s,a) = t
  · rw [ite_eq_left h,
      secondBlock_zero Q S T (s,a) (by simpa only [p, h, ↓reduceIte] using point s a)]
  · simp [h]

theorem secondLaw_grouped (classify : Raw S (messages := messages) (r₁ := r₁)
    (sender := sender) → Θ) (z : ↥(SecondViews S T Q) × Bits (input+1)) :
    secondLaw S T Q z = ∑ t, measuredBlock Q S T classify t z := by
  unfold measuredBlock
  rw [← mean_sum]
  apply mean_congr
  intro s
  rw [Finset.sum_comm]
  have h (a : FirstPath messages r₁) :
      (∑ t, if classify (s,a) = t then secondBlock Q S T (s,a) z else 0) =
        secondBlock Q S T (s,a) z := by simp
  simp_rw [h]
  simp only [Fintype.sum_prod_type, secondBlock]

def Local.publicMap (A : TreeThresholds f₀ (depth n)) (prior : Transcript)
    {b : Fin (input+1) → Bool} (L : Local (n := n) b)
    (c : L.View A) : Option (↥(SecondViews S T Q)) :=
  let raw := prior ++ L.trace c.1 ++ exchanges 0 c.2
  if h : raw ∈ SecondViews S T Q then some ⟨raw,h⟩ else none

private def mapKernel {C V : Type} (map : C → Option V) (c : C) (v : V) : ℝ :=
  if map c = some v then 1 else 0

private theorem mapKernel_nonneg {C V : Type} (map : C → Option V) (c : C) (v : V) :
    0 ≤ mapKernel map c v := by unfold mapKernel; split <;> norm_num

private theorem mapKernel_mass {C V : Type} [Fintype V] (map : C → Option V) (c : C) :
    (∑ v, mapKernel map c v) ≤ 1 := by
  cases h : map c <;> simp [mapKernel, h]

def Local.physicalLaw (A : TreeThresholds f₀ (depth n)) (prior : Transcript)
    {b : Fin (input+1) → Bool} (L : Local (n := n) b) :
    ↥(SecondViews S T Q) × Bits (input+1) → ℝ :=
  viewPush (mapKernel (Local.publicMap Q S T A prior L)) (L.law Q A prior)

theorem Local.physicalLaw_row (A : TreeThresholds f₀ (depth n)) (prior : Transcript)
    {b : Fin (input+1) → Bool} (L : Local (n := n) b)
    (z : ↥(SecondViews S T Q) × Bits (input+1)) :
    Local.physicalLaw Q S T A prior L z =
      ∑ c, if Local.publicMap Q S T A prior L c = some z.1 then L.law Q A prior (c,z.2) else 0 := by
  unfold Local.physicalLaw viewPush mapKernel
  simp_rw [mul_ite, mul_one, mul_zero]

theorem Local.physicalLaw_contracts (A : TreeThresholds f₀ (depth n)) (prior : Transcript)
    {b : Fin (input+1) → Bool} (L : Local (n := n) b) :
    MaskHiding.totalVariation (Local.physicalLaw Q S T A prior L)
      (Root.replace (Local.physicalLaw Q S T A prior L)) ≤
      MaskHiding.totalVariation (L.law Q A prior) (Root.replace (L.law Q A prior)) := by
  simpa only [Local.physicalLaw, zero_div, add_zero] using
    transported _ (mapKernel_nonneg (Local.publicMap Q S T A prior L))
      (mapKernel_mass (Local.publicMap Q S T A prior L)) (L.law Q A prior) (fun _ => 0)

omit [Fintype Θ] in
/-- A local row identification need only be proved at checkpoints with
positive original mass. -/
theorem rows_of_positive (classify : Raw S (messages := messages) (r₁ := r₁)
    (sender := sender) → Θ)
    (laws : Θ → ↥(SecondViews S T Q) × Bits (input+1) → ℝ)
    (fallback : Θ → ↥(SecondViews S T Q) → ℝ)
    (rows : ∀ t, 0 < measuredWeight Q S T classify t → ∀ z,
      measuredBlock Q S T classify t z = measuredWeight Q S T classify t * laws t z +
        fallback t z.1 / Fintype.card (Bits (input+1))) (t : Θ)
    (z : ↥(SecondViews S T Q) × Bits (input+1)) :
    measuredBlock Q S T classify t z = measuredWeight Q S T classify t * laws t z +
      (if 0 < measuredWeight Q S T classify t then fallback t z.1 else 0) /
        Fintype.card (Bits (input+1)) := by
  by_cases h : 0 < measuredWeight Q S T classify t
  · simpa [h] using rows t h z
  · have hz := le_antisymm (le_of_not_gt h) (measuredWeight_nonneg Q S T classify t)
    simp only [measuredBlock_zero Q S T classify t hz z, hz, zero_mul, lt_irrefl,
      ↓reduceIte, zero_div, add_zero]

/-- Native conditional replay after the first opening. Each equation is
local to a measured checkpoint and concerns actual transcript rows. -/
structure Continuation (A : TreeThresholds f₀ (depth n))
    (tapeMembership : Bits (S.senderCoins sender) → Fin (input+1) → Bool) where
  Context : Type
  [contextFinite : Fintype Context]
  classify : Raw S (messages := messages) (r₁ := r₁) (sender := sender) → Context
  transcript : Context → Transcript
  membership : Context → Fin (input+1) → Bool
  recognize : ∀ a, 0 < (firstCheckpoint Q S T a).2 →
    (firstCheckpoint Q S T a).1 = transcript (classify a) ∧
      membership (classify a) = tapeMembership a.1
  childRun : (t : Context) → Local (n := n) (membership t)
  fallback : Context → ↥(SecondViews S T Q) → ℝ
  fallback_nonneg : ∀ t v, 0 ≤ fallback t v
  rows : ∀ t z, measuredBlock Q S T classify t z =
    measuredWeight Q S T classify t *
      Local.physicalLaw Q S T A (transcript t) (childRun t) z +
      fallback t z.1 / Fintype.card (Bits (input+1))

attribute [instance] Continuation.contextFinite

structure Evidence (A : TreeThresholds f₀ (depth n)) where
  tapeMembership : Bits (S.senderCoins sender) → Fin (input+1) → Bool
  continuation : Continuation Q S T A tapeMembership
  width : k n ≤ input+1
  iid : ∀ b, mean (fun s => if tapeMembership s = b then (1 : ℝ) else 0) =
    patternWeight (V19RootReplay.secondCoin A) b

/-- Phase two retains the measured first prefix and averages only the
private-index error at that prefix. -/
theorem Evidence.bound {A : TreeThresholds f₀ (depth n)} (E : Evidence Q S T A) :
    MaskHiding.totalVariation (secondLaw S T Q) (Root.replace (secondLaw S T Q)) ≤
      badError (input+1) delta + entropyError (input+1) := by
  let w := measuredWeight Q S T E.continuation.classify
  let laws := fun t => Local.physicalLaw Q S T A (E.continuation.transcript t) (E.continuation.childRun t)
  let fallback := fun v => ∑ t, E.continuation.fallback t v
  have hlaw : secondLaw S T Q =
      fun z => mixture w laws z + fallback z.1 / Fintype.card (Bits (input+1)) := by
    funext z
    rw [secondLaw_grouped Q S T E.continuation.classify, mixture, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => E.continuation.rows t z)
  rw [hlaw]
  apply weightedHiding (Nat.zero_lt_succ _) (V19RootReplay.firstCoin A) (V19RootReplay.secondCoin A)
    (by norm_num [delta]) (V19RootReplay.secondCovered A) w E.continuation.membership
    (measuredWeight_nonneg Q S T E.continuation.classify)
    (survives Q S T E.continuation.classify E.continuation.membership E.tapeMembership _ (fun a ha => (E.continuation.recognize a ha).2) E.iid)
    laws fallback
  · intro t
    have h := (E.continuation.childRun t).subdistribution Q A (E.continuation.transcript t)
    exact (Local.physicalLaw_contracts Q S T A _ _).trans ((tv_le_mass _ h.1).trans h.2)
  · intro t ht
    exact (Local.physicalLaw_contracts Q S T A _ _).trans ((E.continuation.childRun t).good Q A E.width _ ht)

theorem Evidence.hides {A : TreeThresholds f₀ (depth n)} (E : Evidence Q S T A)
    (test : Outcome → ℝ) (hTest : ∀ z, test z ∈ Set.Icc (0 : ℝ) 1) :
    |mean (fun s : Bits (S.senderCoins sender) =>
      play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁
        (openedBranchGap S T Q test false true s) [])| ≤
      2 * (badError (input+1) delta + entropyError (input+1)) := by
  rw [openedGap_eq_score]
  exact (maskedScore_le (secondLaw S T Q) _ (fun v d => finalScore_range Q test hTest v.val d)).trans
    (mul_le_mul_of_nonneg_left (E.bound Q S T) (by norm_num))

end Measured

section Scheduled

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (K : V19Grid.KeyWire F) (f : FunctionFamily d) (normal : output n 0 < n)
  (A : TreeThresholds (f n) (depth n))

/-- Prefix-resolved statistical replay for the selected v19 code. -/
abbrev SelectedEvidence := Evidence Q ((V19Grid.schedule K f).setup n)
  (V19RootReplay.selectedCode K f normal A) A

end Scheduled

end
end OwfCommit.V19PrefixHiding
