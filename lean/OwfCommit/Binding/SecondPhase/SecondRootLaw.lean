import OwfCommit.Binding.SecondPhase.SecondPlan
import OwfCommit.Recording.Roots.RootWireLaw
import OwfCommit.Binding.SecondPhase.SecondWireRows

/-! Exact physical rows of the compiled second phase at a measured prefix. -/
namespace OwfCommit.SecondRootLaw

open ClassicalInteraction InteractiveHashing InterleavedHiding NativeHonestTree NativeSubtreeHiding
open ThresholdParameters PrefixHiding OpenedRecursion RootWireLaw SeededTreeHiding
open TwoPhaseCommitment TwoPhaseReplay SharedHiding NativePhaseHiding
open scoped Classical

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] PrefixHiding.spec

variable {n d input : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
variable {messages : Finset Message} (Q : ReplyPolicy messages)

private abbrev N := PrefixHiding.spec A input

/-- The relative wire keeps exactly the scheduled child exchanges and the
last native root block. The adaptive policy still uses the full history. -/
def wireRow (prior wire : Transcript) {b : Fin (input+1) → Bool}
    (L : Local (n := n) b) (index : Bits (input+1)) : ℝ :=
  ∑ c : L.View A, if L.trace c.1 ++ exchanges 0 c.2 = wire then L.law Q A prior (c,index) else 0

private theorem local_atom (prior : Transcript) {b : Fin (input+1) → Bool} (L : Local (n := n) b)
    (path : L.run.Path) (t : PublicTranscript (N A (input := input)).challenges (input+1)) (index : Bits (input+1)) :
    L.law Q A prior ((path,t),index) =
      wireMass (shiftPolicy Q prior) (L.trace path) (exchanges 0 t) *
        ∑ z : Fin (input+1) → Bits (k n), L.run.joint L.tapes path z *
          seedsAt (N A (input := input)) (NativeTargetHash.pack z) t index := by
  let S := N A (input := input)
  let p := L.run.joint L.tapes path
  let start := prior ++ L.trace path
  change Root.weight (policyReceiver Q S.challenges S.outputWidth 0 start 1) t *
    SeededTreeHiding.label (RootReplay.hash (Nat.zero_lt_succ (n := input)) A true) p
      ((NativeNodeHiding.encoding S).symm (lookup t index)) = _
  rw [RootReplay.packedPrior (Nat.zero_lt_succ (n := input)) A true p (lookup t index),
    NativeNodeHiding.nativeFiber S (p ∘ NativeTargetHash.pack.symm) Q start t index,
    SecondWireRows.wireMass_shift Q prior (L.trace path)]
  apply congrArg (wireMass Q start (exchanges 0 t) * ·)
  rw [← (NativeTargetHash.pack (d := k n) (m := input+1)).sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Function.comp_apply, Equiv.symm_apply_apply, seedsAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun seed _ => by split_ifs <;> simp [div_eq_mul_inv, p, S]

private theorem wireRow_test (prior wire : Transcript) {b : Fin (input+1) → Bool}
    (L : Local (n := n) b) (index : Bits (input+1)) :
    wireRow A Q prior wire L index =
      ∑ path : L.run.Path, ∑ z : Fin (input+1) → Bits (k n), L.run.joint L.tapes path z *
        (if L.trace path = childrenWire (N A (input := input)) wire then
          wireMass (shiftPolicy Q prior) (L.trace path) (rootWire (N A (input := input)) wire) *
            seedMass (N A (input := input)) (NativeTargetHash.pack z) (rootWire (N A (input := input)) wire) index
        else 0) := by
  let S := N A (input := input)
  unfold wireRow
  change (∑ c : L.run.Path × PublicTranscript S.challenges (input+1),
    if L.trace c.1 ++ exchanges 0 c.2 = wire then L.law Q A prior (c,index) else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro path _
  simp only [← finish_eq]
  calc
    _ = ∑ t : PublicTranscript S.challenges (input+1), ∑ z : Fin (input+1) → Bits (k n),
        L.run.joint L.tapes path z * (if L.trace path ++ exchanges 0 t = wire then
          wireMass (shiftPolicy Q prior) (L.trace path) (exchanges 0 t) *
            seedsAt S (NativeTargetHash.pack z) t index else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      erw [local_atom A Q prior L path t index]
      by_cases same : L.trace path ++ exchanges 0 t = wire
      · simp only [same, ite_true, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      · simp [same]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [finish, Finset.mul_sum]
      rfl

variable {normal : output n 0 < n} (P : OpenedRecursion.RootSchedule A normal input)

/-- Fixed-wire output of the canonical second-phase schedule followed by
the native root on the fresh seed. -/
def secondRead (x : Fin (input+1) → Tape A (input+1) normal (depth n))
    (seed : Bits (N A (input := input)).seedWidth) (wire : Transcript) : Option (Bits (input+1)) :=
  (ScheduleRead.read P.visits x (childrenWire (N A (input := input)) wire)).bind fun y =>
    rootRead (N A (input := input)) (NativeTargetHash.pack y) seed (rootWire (N A (input := input)) wire)

/-- The normalized node likelihood for each typed first opening. -/
def openedTape (i : Fin (input+1)) : Tape A (input+1) normal (depth n) → ℝ :=
  NativeNodeHiding.normalize (opened A (input+1) normal Q (P.children i).opening)

/-- Probability of deterministic wire completion under the typed normalized
opened tape product and a fresh uniform root seed. -/
def completedMass (wire : Transcript) (index : Bits (input+1)) : ℝ :=
  ∑ x : Fin (input+1) → Tape A (input+1) normal (depth n),
    (∏ i, openedTape A Q P i (x i)) * ∑ seed : Bits (N A (input := input)).seedWidth,
      if secondRead A P x seed wire = some index then (Fintype.card (Bits (N A (input := input)).seedWidth) : ℝ)⁻¹ else 0

/-- The compiled second-phase row preserves the original receiver likelihood
at the global prefix, including all adaptive replies on this wire. -/
theorem compiled_wire (prior wire : Transcript) (index : Bits (input+1)) (pattern : Fin (input+1) → Bool)
    (positive : ∀ i, 0 < ∑ x, opened A (input+1) normal Q (P.children i).opening x)
    (marks : ∀ i, pattern i = true → (P.children i).opening.selected A (input+1) normal = true) :
    wireRow A Q prior wire (OpenedRecursion.RootSchedule.localRun Q P Q prior pattern positive marks) index =
      wireMass Q prior wire * completedMass A Q P wire index := by
  let S := N A (input := input)
  let policy := shiftPolicy Q prior
  let table : ReplyTable (WireWord P.bound) := ReplyTable.ofPolicy policy WireWord.wire
  let C := P.visits.compile table []
  let L := OpenedRecursion.RootSchedule.localRun Q P Q prior pattern positive marks
  let p := childrenWire S wire
  let u := rootWire S wire
  let W := wireMass policy p u
  let score := fun y : Fin (input+1) → Bits (k n) => W * seedMass S (NativeTargetHash.pack y) u index
  let law := openedTape A Q P
  have initial := wireRow_test A Q prior wire L index
  have comp : wireRow A Q prior wire L index = C.test law (fun seen y => if seen = [] ++ p then score y else 0) := by
    refine initial.trans ?_
    change (∑ c : C.run.Path, ∑ y : Fin (input+1) → Bits (k n), C.run.joint law c y *
      (if C.view c = p then wireMass policy (C.view c) u * seedMass S (NativeTargetHash.pack y) u index else 0)) = _
    unfold Scheduled.Compiled.test
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro y _
    by_cases same : C.view c = p <;> simp [same, score, W]
  have whole : wireMass Q prior wire = wireMass policy [] p * W := by
    have shift := SecondWireRows.wireMass_shift Q prior [] wire
    have same : p ++ u = wire := List.take_append_drop _ _
    calc
      _ = wireMass policy [] wire := by simpa [policy] using shift.symm
      _ = _ := (congrArg (wireMass policy []) same.symm).trans (OpeningLikelihood.wireMass_append policy [] p u)
  calc
    _ = C.test law (fun seen y => if seen = [] ++ p then score y else 0) := comp
    _ = ∑ x : Fin (input+1) → Tape A (input+1) normal (depth n), (∏ j, law j (x j)) *
        (wireMass policy [] p * (ScheduleRead.read P.visits x p).elim 0 score) := by
      unfold C
      rw [Scheduled.compile_test]
      apply Finset.sum_congr rfl
      intro x _
      exact congrArg ((∏ j, law j (x j)) * ·) (ScheduleRead.replay_wire policy P.visits x [] p score)
    _ = _ := by
      unfold completedMass
      rw [whole, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      cases read : ScheduleRead.read P.visits x p with
      | none =>
        have absent (seed : Bits S.seedWidth) : secondRead A P x seed wire = none := by
          change (ScheduleRead.read P.visits x p).bind _ = none
          rw [read]
          rfl
        simp [absent]
      | some y =>
        have known (seed : Bits S.seedWidth) : secondRead A P x seed wire = rootRead S (NativeTargetHash.pack y) seed u := by
          change (ScheduleRead.read P.visits x p).bind _ = _
          rw [read]
          rfl
        simp only [Option.elim, score, known]
        change (∏ j, law j (x j)) * (wireMass policy [] p * (W * seedMass S (NativeTargetHash.pack y) u index)) =
          (wireMass policy [] p * W) * ((∏ j, law j (x j)) * seedMass S (NativeTargetHash.pack y) u index)
        ring

section Physical

variable {H : HonestOpening.Primitives} {r₁ r₂ sender receiver : ℕ}
  (S : CopySetup H input) (T : TreeCode H input r₁ r₂ sender receiver)

private theorem publicMap_eq (prior : Transcript) {b : Fin (input+1) → Bool} (L : Local (n := n) b)
    (c : L.View A) (view : ↥(SecondViews S T Q)) :
    Local.publicMap Q S T A prior L c = some view ↔ prior ++ L.trace c.1 ++ exchanges 0 c.2 = view.val := by
  let raw := prior ++ L.trace c.1 ++ exchanges 0 c.2
  change (if h : raw ∈ SecondViews S T Q then some ⟨raw,h⟩ else none) = some view ↔ raw = view.val
  by_cases seen : raw ∈ SecondViews S T Q
  · simp only [dite_eq_left seen, Option.some.injEq]
    exact Subtype.ext_iff
  · have miss : raw ≠ view.val := fun eq => seen (eq.symm ▸ view.property)
    simp [seen, miss]

theorem physicalLaw_wireRow (prior wire : Transcript) {b : Fin (input+1) → Bool} (L : Local (n := n) b)
    (z : ↥(SecondViews S T Q) × Bits (input+1)) (view : z.1.val = prior ++ wire) :
    Local.physicalLaw Q S T A prior L z = wireRow A Q prior wire L z.2 := by
  rw [Local.physicalLaw_row]
  unfold wireRow
  apply Finset.sum_congr rfl
  intro c _
  apply ite_cond_congr
  apply propext
  rw [publicMap_eq A Q S T prior L c z.1, view, List.append_assoc]
  exact ⟨List.append_cancel_left, fun same => congrArg (prior ++ ·) same⟩

theorem physicalLaw_outside (prior : Transcript) {b : Fin (input+1) → Bool} (L : Local (n := n) b)
    (z : ↥(SecondViews S T Q) × Bits (input+1)) (absent : ¬prior <+: z.1.val) :
    Local.physicalLaw Q S T A prior L z = 0 := by
  rw [Local.physicalLaw_row]
  apply Finset.sum_eq_zero
  intro c _
  apply ite_eq_right
  intro hit
  exact absent ⟨L.trace c.1 ++ exchanges 0 c.2,
    by simpa only [List.append_assoc] using (publicMap_eq A Q S T prior L c z.1).1 hit⟩

/-- At a completed physical view extending the measured prefix, the
compiled law has exactly the canonical normalized tape row. -/
theorem physicalLaw_compiled (prior wire : Transcript) (pattern : Fin (input+1) → Bool)
    (positive : ∀ i, 0 < ∑ x, opened A (input+1) normal Q (P.children i).opening x)
    (marks : ∀ i, pattern i = true → (P.children i).opening.selected A (input+1) normal = true)
    (z : ↥(SecondViews S T Q) × Bits (input+1)) (view : z.1.val = prior ++ wire) :
    Local.physicalLaw Q S T A prior (OpenedRecursion.RootSchedule.localRun Q P Q prior pattern positive marks) z =
      wireMass Q prior wire * completedMass A Q P wire z.2 := by
  rw [physicalLaw_wireRow A Q S T prior wire _ z view, compiled_wire A Q P]

end Physical
end
end OwfCommit.SecondRootLaw
