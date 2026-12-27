import OwfCommit.Protocol.ScheduledSecurity
import OwfCommit.Trees.NativeNodeHiding

/-! The root experiment at the threshold selected by the final overlap level. -/
namespace OwfCommit.RootReplay

open ClassicalInteraction InteractiveHashing NativeHonestTree
open NativePhaseHiding NativeRootHiding SeededTreeHiding
open TwoPhaseCommitment TwoPhaseReplay ThresholdParameters
open scoped BigOperators Classical

noncomputable section

variable {n d₀ : ℕ} {f₀ : Bits n → Bits d₀}

/-- The first marginal of the amplified overlap at the root's children. -/
def firstCoin (A : TreeThresholds f₀ (depth n)) : Set.Icc (0 : ℝ) 1 :=
  let s := lastLevel A
  ⟨Overlap.childMass s.weight s.first,
    ⟨(by norm_num : (0 : ℝ) ≤ 1/14).trans (root_marginals A).1, (root_marginals A).2.1⟩⟩

/-- The second marginal of the same level, taken under its original weights. -/
def secondCoin (A : TreeThresholds f₀ (depth n)) : Set.Icc (0 : ℝ) 1 :=
  let s := lastLevel A
  ⟨Overlap.childMass s.weight s.second,
    ⟨(by linarith [(root_marginals A).2.1, (root_marginals A).2.2.1]),
      (root_marginals A).2.2.2⟩⟩

theorem firstCovered (A : TreeThresholds f₀ (depth n)) : delta ≤ firstCoin A :=
  (root_marginals A).1

theorem secondCovered (A : TreeThresholds f₀ (depth n)) :
    1 - firstCoin A + delta ≤ (secondCoin A : ℝ) :=
  (root_marginals A).2.2.1

theorem entropy (n : ℕ) : (120 : ℝ) ≤ delta * k n := by
  have h : (1680 : ℝ) ≤ k n := by exact_mod_cast k_min n
  unfold delta
  linarith

private theorem naturalWidth (n : ℕ) : k n ≤ output n 0 := Nat.le_add_right _ _

private def phaseWidth (N : ℕ) (A : TreeThresholds f₀ (depth n)) (second : Bool) :=
  if second then secondWidth N (k n) (firstCoin A) delta
  else firstWidth N (k n) (firstCoin A) delta

private theorem phaseWidth_eq (N : ℕ) (A : TreeThresholds f₀ (depth n)) (second : Bool) :
    phaseWidth N A second = rootHash N (k n) (selected A N).2.2.val second := by
  have h := rootIndex_widths N (k n) (firstCoin A) (firstCoin A).2.2
  cases second
  · exact h.1.symm
  · exact h.2.symm

/-- The native root spec, written with the phase theorem's hash width. -/
abbrev phaseSpec {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n)) (second : Bool) :
    NodeSpec :=
  { inputWidth := N * k n
    outputWidth := N
    hashWidth := phaseWidth N A second
    outputFit := (rootSpec n N (selected A N).2.2 hN second).outputFit
    hashFit := by
      rw [phaseWidth_eq]
      exact (rootSpec n N (selected A N).2.2 hN second).hashFit }

theorem phaseSpec_eq {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n)) (second : Bool) :
    phaseSpec hN A second = rootSpec n N (selected A N).2.2 hN second := by
  simp only [phaseSpec, ThresholdParameters.rootSpec, phaseWidth_eq]

theorem shape_root {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n))
    (normal : output n 0 < n) :
    NativeTreeProtocol.rootSpec (tree d₀ (selected A N) normal hN) =
      (phaseSpec hN A false, phaseSpec hN A true) := by
  simp only [phaseSpec_eq]
  rfl

/-- Packing agrees with the ordered concatenation read by a native parent. -/
theorem pack_wire {N m : ℕ} (children : Fin N → Bits m) :
    List.ofFn (NativeTargetHash.pack children) = (List.ofFn fun i => List.ofFn (children i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have fits : i.val * m + j.val < N * m := calc
    _ < (i.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ N * m := Nat.mul_le_mul_right _ i.isLt
  have index : (⟨i.val * m + j.val, fits⟩ : Fin (N * m)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [index]
  change children (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  simp

def hash {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n)) (second : Bool) :
    Bits (phaseSpec hN A second).seedWidth → (Fin N → Bits (k n)) →
      Bits (phaseSpec hN A second).hashWidth :=
  fun seed children => NativeNodeHiding.Hash (phaseSpec hN A second) seed
    (NativeTargetHash.pack children)

theorem universal {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n)) (second : Bool) :
    UniformCollisions (hash hN A second) := by
  intro x y h
  exact NativeToeplitz.node (phaseSpec hN A second) _ _ (NativeTargetHash.pack.injective.ne h)

/-- The root hash is the native tree hash on the serialized child indices. -/
theorem hash_wire {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n)) (second : Bool)
    (seed : Bits (phaseSpec hN A second).seedWidth) (children : Fin N → Bits (k n)) :
    NativeTreeProtocol.nodeHash (phaseSpec hN A second).hashWidth (List.ofFn seed)
      (List.ofFn fun i => List.ofFn (children i)).flatten = List.ofFn (hash hN A second seed children) := by
  rw [← pack_wire]
  exact (NativeTreeProtocol.nodePrimitives id (fun _ _ => []) (fun _ _ => false)).hash
    (phaseSpec hN A second) seed (NativeTargetHash.pack children)

theorem encoding_label {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n)) (second : Bool)
    (seed : Bits (phaseSpec hN A second).seedWidth) (children : Fin N → Bits (k n)) :
    NativeNodeHiding.encoding (phaseSpec hN A second) (seed, hash hN A second seed children) =
      (phaseSpec hN A second).label (NativeTargetHash.pack children) seed := rfl

/-- The child experiment supplies its public path, including first openings
when they precede the second root. -/
structure LocalRun (N childWidth : ℕ) (coin : Set.Icc (0 : ℝ) 1) where
  X : Type
  M : Type
  [xFinite : Fintype X]
  [mFinite : Fintype M]
  [mNonempty : Nonempty M]
  tapes : ChildTapes N X coin
  child : Fin N → InterleavedHiding.Protocol X (Bits childWidth) M
  run : InterleavedHiding.Run child
  legal : run.valid
  trace : run.Path → Transcript
  selected : ∀ i g, (child i).Attains (tapes.conditional i true) g →
    g ≤ NativeNodeHiding.weakRate childWidth

attribute [instance] LocalRun.xFinite LocalRun.mFinite LocalRun.mNonempty

def rootRun {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n)) (second : Bool)
    {coin : Set.Icc (0 : ℝ) 1} {messages : Finset Message} (Q : ReplyPolicy messages)
    (L : LocalRun N (k n) coin) :
    RootRun N (phaseSpec hN A second).hashWidth (k n) coin where
  X := L.X
  Y := Bits (k n)
  M := L.M
  S := Bits (phaseSpec hN A second).seedWidth
  tapes := L.tapes
  child := L.child
  run := L.run
  legal := L.legal
  hash := hash hN A second
  universal := universal hN A second
  rounds := (phaseSpec hN A second).challenges
  encoding := NativeNodeHiding.encoding (phaseSpec hN A second)
  receiver path := policyReceiver Q _ N 0 (L.trace path) 1
  valid path := policyReceiver_valid Q _ N 0 (L.trace path) 1 (by norm_num)
  selected := L.selected

theorem packedPrior {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n))
    (second : Bool) (p : (Fin N → Bits (k n)) → ℝ)
    (z : Bits ((phaseSpec hN A second).outputWidth + (phaseSpec hN A second).challenges)) :
    label (hash hN A second) p ((NativeNodeHiding.encoding (phaseSpec hN A second)).symm z) =
      NativeNodeHiding.labelPrior (phaseSpec hN A second) (p ∘ NativeTargetHash.pack.symm) z := by
  unfold NativeNodeHiding.labelPrior label InterleavedHiding.push
  congr 1
  rw [← (NativeTargetHash.pack (d := k n) (m := N)).sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hash]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with h <;> simp [h]

/-- At every completed root transcript and index, the root experiment has
exactly the local interpreter's mass after packing its child index tuple. -/
theorem rootRun_wire {N : ℕ} (hN : 0 < N) (A : TreeThresholds f₀ (depth n)) (second : Bool)
    {coin : Set.Icc (0 : ℝ) 1} {messages : Finset Message} (Q : ReplyPolicy messages)
    (L : LocalRun N (k n) coin) (path : L.run.Path)
    (t : PublicTranscript (phaseSpec hN A second).challenges N) (index : Bits N) :
    let spec := phaseSpec hN A second
    (rootRun hN A second Q L).law ((path,t),index) =
      wireMass Q (L.trace path) (exchanges 0 t) *
        ∑ x : Bits spec.inputWidth, ∑ seed : Bits spec.seedWidth,
          if spec.localRun x seed (exchanges 0 t) = .complete t ∧
            privateIndex (m := spec.challenges) (spec.label x seed) = index
          then L.run.joint L.tapes.law path (NativeTargetHash.pack.symm x) /
            Fintype.card (Bits spec.seedWidth) else 0 := by
  let spec := phaseSpec hN A second
  let p := L.run.joint L.tapes.law path
  change Root.weight (policyReceiver Q spec.challenges spec.outputWidth 0 (L.trace path) 1) t *
    label (hash hN A second) p ((NativeNodeHiding.encoding spec).symm (lookup t index)) = _
  rw [packedPrior hN A second p (lookup t index)]
  rw [NativeNodeHiding.nativeFiber spec (p ∘ NativeTargetHash.pack.symm) Q (L.trace path) t index]
  congr 1

section Wire

variable {H : HonestOpening.Primitives} {input r₁ r₂ sender receiver : ℕ}
  {messages : Finset Message} (Q : ReplyPolicy messages)
  (T : TreeCode H input r₁ r₂ sender receiver) (S : CopySetup H input)

def firstRoot (A : TreeThresholds f₀ (depth n)) (L : LocalRun (input+1) (k n) (firstCoin A)) :
    RootRun (input+1) (firstWidth (input+1) (k n) (firstCoin A) delta) (k n) (firstCoin A) :=
  rootRun (Nat.zero_lt_succ _) A false Q L

def secondRoot (A : TreeThresholds f₀ (depth n)) (L : LocalRun (input+1) (k n) (secondCoin A)) :
    RootRun (input+1) (secondWidth (input+1) (k n) (firstCoin A) delta) (k n) (secondCoin A) :=
  rootRun (Nat.zero_lt_succ _) A true Q L

private def publicRow (views : Finset Transcript) (t : Transcript) : Option (↥views) :=
  if h : t ∈ views then some ⟨t,h⟩ else none

def firstPublic (A : TreeThresholds f₀ (depth n))
    (L : LocalRun (input+1) (k n) (firstCoin A)) (c : (firstRoot Q A L).View) :
    Option (↥(FirstViews T Q)) :=
  publicRow (FirstViews T Q) (L.trace c.1 ++ exchanges 0 c.2)

def secondPublic (A : TreeThresholds f₀ (depth n))
    (L : LocalRun (input+1) (k n) (secondCoin A)) (c : (secondRoot Q A L).View) :
    Option (↥(SecondViews S T Q)) :=
  publicRow (SecondViews S T Q) (L.trace c.1 ++ exchanges 0 c.2)

/-- The pointwise identification of the actual first pre-mask transcript law. -/
structure FirstRows (A : TreeThresholds f₀ (depth n))
    (L : LocalRun (input+1) (k n) (firstCoin A)) where
  fallback : ↥(FirstViews T Q) → ℝ
  nonneg : ∀ v, 0 ≤ fallback v
  row : ∀ z, firstPrior T Q z =
    (∑ c, if firstPublic Q T A L c = some z.1 then (firstRoot Q A L).law (c,z.2) else 0) +
      fallback z.1 / Fintype.card (Bits (input+1))

/-- The pointwise identification of the actual second pre-mask transcript law. -/
structure SecondRows (A : TreeThresholds f₀ (depth n))
    (L : LocalRun (input+1) (k n) (secondCoin A)) where
  fallback : ↥(SecondViews S T Q) → ℝ
  nonneg : ∀ v, 0 ≤ fallback v
  row : ∀ z, secondLaw S T Q z =
    (∑ c, if secondPublic Q T S A L c = some z.1 then (secondRoot Q A L).law (c,z.2) else 0) +
      fallback z.1 / Fintype.card (Bits (input+1))

def firstEvidence (A : TreeThresholds f₀ (depth n)) (width : k n ≤ input+1)
    (L : LocalRun (input+1) (k n) (firstCoin A)) (rows : FirstRows Q T A L) :
    FirstEvidence T Q where
  childWidth := k n
  coin := firstCoin A
  covered := firstCovered A
  width := width
  entropy := entropy n
  root := firstRoot Q A L
  wire := WireReplay.ofPublicMap (firstPublic Q T A L) rows.fallback rows.nonneg rows.row

def secondEvidence (A : TreeThresholds f₀ (depth n)) (width : k n ≤ input+1)
    (L : LocalRun (input+1) (k n) (secondCoin A)) (rows : SecondRows Q T S A L) :
    SecondEvidence S T Q where
  childWidth := k n
  firstCoin := firstCoin A
  secondCoin := secondCoin A
  firstCovered := firstCovered A
  covered := secondCovered A
  width := width
  entropy := entropy n
  root := secondRoot Q A L
  wire := WireReplay.ofPublicMap (secondPublic Q T S A L) rows.fallback rows.nonneg rows.row

end Wire

section Scheduled

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) {n : ℕ}
  (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))

theorem threshold_selected :
    ProtocolGrid.thresholdAt K f n normal (ScheduledSecurity.selectedIndex K f normal A) =
      selected A (ProtocolGrid.rootPred F n+1) :=
  (ProtocolGrid.thresholdAt K f n normal).apply_symm_apply _

/-- The two phase specs occur at the normal code chosen by the schedule selector. -/
theorem selected_shape :
    NativeTreeProtocol.rootSpec (tree (d n)
      (ProtocolGrid.thresholdAt K f n normal (ScheduledSecurity.selectedIndex K f normal A))
      normal (Nat.zero_lt_succ _)) =
      (phaseSpec (Nat.zero_lt_succ (ProtocolGrid.rootPred F n)) A false,
        phaseSpec (Nat.zero_lt_succ (ProtocolGrid.rootPred F n)) A true) := by
  rw [threshold_selected]
  exact shape_root _ A normal

/-- Both phases use exactly the child width from the last scheduled level. -/
theorem selectedChildWidths (start : ℕ) :
    let W := widths (d n) (ProtocolGrid.thresholdAt K f n normal (ScheduledSecurity.selectedIndex K f normal A)) normal
    let roots := NativeTreeProtocol.rootSpec (Shape.regular W (depth n) start)
    (roots.1.outputWidth, roots.2.outputWidth) = (k n, k n) := by
  let θ := ProtocolGrid.thresholdAt K f n normal (ScheduledSecurity.selectedIndex K f normal A)
  have roots (j : ℕ) :
      NativeTreeProtocol.rootSpec (Shape.regular (widths (d n) θ normal) j start) =
        widths (d n) θ normal j := by
    cases j <;> rfl
  dsimp only
  rw [roots, width_output, final_output]

/-- Relate the selected shape to the root count used by the scheduled code. -/
theorem selected_shape_width :
    tree (d n) (ProtocolGrid.thresholdAt K f n normal (ScheduledSecurity.selectedIndex K f normal A))
        normal (Nat.zero_lt_succ _) =
      let N := (ProtocolGrid.schedule K f).inputPred n + 1
      let hN : 0 < N := Nat.zero_lt_succ _
      Shape.thresholdTree N (depth n)
        (phaseSpec hN A false, phaseSpec hN A true)
        (widths (d n) (selected A N) normal) := by
  rw [threshold_selected]
  let shape (pred : ℕ) :=
    Shape.thresholdTree (pred+1) (depth n)
      (phaseSpec (Nat.zero_lt_succ pred) A false, phaseSpec (Nat.zero_lt_succ pred) A true)
      (widths (d n) (selected A (pred+1)) normal)
  calc
    _ = shape (ProtocolGrid.rootPred F n) := by simp only [shape, phaseSpec_eq, tree]
    _ = shape ((ProtocolGrid.schedule K f).inputPred n) :=
      congrArg shape (ProtocolGrid.inputPred_eq K f n).symm

include normal in
theorem scheduledWidth : k n ≤ (ProtocolGrid.schedule K f).inputPred n+1 := by
  have hn : 1 ≤ n := by omega
  rw [ProtocolGrid.inputWidth K f n hn]
  exact ((naturalWidth n).trans normal.le).trans (F.width_ge n)

abbrev selectedCode := (ProtocolGrid.schedule K f).tree n (ScheduledSecurity.selectedIndex K f normal A) 0

theorem selected_code_checked :
    HEq (selectedCode K f normal A)
      (ProtocolGrid.normalCode (f n) normal (K.target n) ToeplitzMask.bitHash (selected A (ProtocolGrid.rootPred F n+1))) := by
  simpa only [threshold_selected] using
    ProtocolGrid.threshold_code K f n normal (ScheduledSecurity.selectedIndex K f normal A) 0

/-- At the selected public variant, local child experiments and pointwise
identification of measured transcripts suffice to construct replay. -/
theorem replay
    (first : ∀ {messages : Finset Message} (Q : ReplyPolicy messages),
      ∃ L : LocalRun ((ProtocolGrid.schedule K f).inputPred n+1) (k n) (firstCoin A),
        Nonempty (FirstRows Q (selectedCode K f normal A) A L))
    (second : ∀ {messages : Finset Message} (Q : ReplyPolicy messages),
      ∃ L : LocalRun ((ProtocolGrid.schedule K f).inputPred n+1) (k n) (secondCoin A),
        Nonempty (SecondRows Q (selectedCode K f normal A) ((ProtocolGrid.schedule K f).setup n) A L)) :
    ScheduledSecurity.Replay K f n normal A where
  first Q := by
    obtain ⟨L,⟨rows⟩⟩ := first Q
    exact ⟨firstEvidence Q _ A (scheduledWidth K f normal) L rows⟩
  second Q := by
    obtain ⟨L,⟨rows⟩⟩ := second Q
    exact ⟨secondEvidence Q _ _ A (scheduledWidth K f normal) L rows⟩

end Scheduled

end
end OwfCommit.RootReplay
