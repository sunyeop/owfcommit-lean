import OwfCommit.Trees.RecursiveTape
import OwfCommit.Opening.OpeningLikelihood
import OwfCommit.Binding.ScheduleRead

/-! Original-weight root rows on a fixed physical transcript. -/
namespace OwfCommit.RootWireLaw

open ClassicalInteraction InteractiveHashing NativeHonestTree InterleavedHiding
open NativeSubtreeHiding NativePhaseHiding ThresholdParameters RootReplay OpeningLikelihood
open scoped Classical

noncomputable section

variable {messages : Finset Message}

def childrenWire (N : NodeSpec) (w : Transcript) : Transcript := w.take (w.length - N.rounds)

def rootWire (N : NodeSpec) (w : Transcript) : Transcript := w.drop (w.length - N.rounds)

/-- The deterministic native root index on a wire suffix. An incomplete
or invalid suffix has no root index. -/
def rootRead (N : NodeSpec) (input : Bits N.inputWidth) (seed : Bits N.seedWidth)
    (suffix : Transcript) : Option (Bits N.outputWidth) :=
  match N.localRun input seed suffix with
  | .complete _ => some (privateIndex (m := N.challenges) (N.label input seed))
  | _ => none

private theorem wire_eq {S : NodeSpec} (p w : Transcript) (t : PublicTranscript S.challenges S.outputWidth) :
    p ++ exchanges 0 t = w ↔ p = childrenWire S w ∧ exchanges 0 t = rootWire S w := by
  constructor
  · intro eq
    have len : (exchanges 0 t).length = S.rounds := exchanges_length 0 t
    have cut : w.length - S.rounds = p.length := by
      rw [← eq, List.length_append, len, Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · rw [childrenWire, cut, ← eq, List.take_left]
    · rw [rootWire, cut, ← eq, List.drop_left]
  · rintro ⟨hp, ht⟩
    rw [hp, ht]
    exact List.take_append_drop _ _

def seedsAt (S : NodeSpec) (x : Bits S.inputWidth) (t : PublicTranscript S.challenges S.outputWidth)
    (i : Bits S.outputWidth) : ℝ :=
  ∑ seed : Bits S.seedWidth, if S.localRun x seed (exchanges 0 t) = .complete t ∧
      privateIndex (m := S.challenges) (S.label x seed) = i
    then (Fintype.card (Bits S.seedWidth) : ℝ)⁻¹ else 0

def seedMass (S : NodeSpec) (x : Bits S.inputWidth) (w : Transcript) (i : Bits S.outputWidth) : ℝ :=
  ∑ seed : Bits S.seedWidth, if rootRead S x seed w = some i then (Fintype.card (Bits S.seedWidth) : ℝ)⁻¹ else 0

private theorem sum_seedsAt (S : NodeSpec) (x : Bits S.inputWidth) (w : Transcript) (i : Bits S.outputWidth) :
    (∑ t : PublicTranscript S.challenges S.outputWidth, if exchanges 0 t = w then seedsAt S x t i else 0) =
      seedMass S x w i := by
  simp only [seedsAt, seedMass, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro seed _
  have miss (u : PublicTranscript S.challenges S.outputWidth)
      (notComplete : S.localRun x seed w ≠ .complete u) :
      (if exchanges 0 u = w then
        (if S.localRun x seed (exchanges 0 u) = .complete u ∧
            privateIndex (m := S.challenges) (S.label x seed) = i then
          (Fintype.card (Bits S.seedWidth) : ℝ)⁻¹ else 0) else 0) = 0 := by
    by_cases eq : exchanges 0 u = w <;> simp [eq, notComplete]
  cases run : S.localRun x seed w with
  | send msg =>
    rw [show rootRead S x seed w = none by simp [rootRead,run]]
    simp only [reduceCtorEq, ite_false]
    exact Finset.sum_eq_zero fun u _ => miss u (by simp [run])
  | abort =>
    rw [show rootRead S x seed w = none by simp [rootRead,run]]
    simp only [reduceCtorEq, ite_false]
    exact Finset.sum_eq_zero fun u _ => miss u (by simp [run])
  | complete t =>
    have suffix := (complete_exchange 0 (S.label x seed) w t run).1
    rw [Finset.sum_eq_single t]
    · rw [ite_eq_left suffix.symm]
      simp only [rootRead, run, Option.some.injEq, ← suffix, true_and]
    · intro u _ ne
      exact miss u (by simp [run, Ne.symm ne])
    · simp

def finish (S : NodeSpec) (Q : ReplyPolicy messages) (w : Transcript) (i : Bits S.outputWidth)
    (p : Transcript) (x : Bits S.inputWidth) : ℝ :=
  ∑ t : PublicTranscript S.challenges S.outputWidth,
    if p ++ exchanges 0 t = w then wireMass Q p (exchanges 0 t) * seedsAt S x t i else 0

theorem finish_eq (S : NodeSpec) (Q : ReplyPolicy messages) (w : Transcript) (i : Bits S.outputWidth)
    (p : Transcript) (x : Bits S.inputWidth) :
    finish S Q w i p x =
      if p = childrenWire S w then wireMass Q p (rootWire S w) * seedMass S x (rootWire S w) i else 0 := by
  unfold finish
  by_cases hit : p = childrenWire S w
  · rw [ite_eq_left hit, ← sum_seedsAt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases same : exchanges 0 t = rootWire S w
    · have matched := (wire_eq p w t).2 ⟨hit,same⟩
      rw [ite_eq_left matched, ite_eq_left same, same]
    · have missed : p ++ exchanges 0 t ≠ w := fun h => same ((wire_eq p w t).1 h).2
      rw [ite_eq_right missed, ite_eq_right same, mul_zero]
  · rw [ite_eq_right hit]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => hit ((wire_eq p w t).1 h).1)

section Root

variable {n d N : ℕ} {f : Bits n → Bits d} (hN : 0 < N) (A : TreeThresholds f (depth n))
  (second : Bool) (Q : ReplyPolicy messages) {coin : Set.Icc (0 : ℝ) 1}
  (L : LocalRun N (k n) coin)

private abbrev S := phaseSpec hN A second

/-- Push the abstract completed root views onto their exact physical wire. -/
def wireRow (w : Transcript) (i : Bits N) : ℝ :=
  ∑ z : (rootRun hN A second Q L).View,
    if L.trace z.1 ++ exchanges 0 z.2 = w then (rootRun hN A second Q L).law (z,i) else 0

private theorem root_atoms (path : L.run.Path) (t : PublicTranscript (S hN A second).challenges N) (i : Bits N) :
    (rootRun hN A second Q L).law ((path,t),i) =
      wireMass Q (L.trace path) (exchanges 0 t) *
        ∑ x : Fin N → Bits (k n), L.run.joint L.tapes.law path x * seedsAt (S hN A second) (NativeTargetHash.pack x) t i := by
  rw [rootRun_wire]
  dsimp only
  apply congrArg (wireMass Q (L.trace path) (exchanges 0 t) * ·)
  rw [← (NativeTargetHash.pack (m := N) (d := k n)).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.symm_apply_apply, seedsAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro seed _
  split_ifs <;> simp [div_eq_mul_inv]

theorem wireRow_test (w : Transcript) (i : Bits N) :
    wireRow hN A second Q L w i =
      ∑ path : L.run.Path, ∑ x : Fin N → Bits (k n), L.run.joint L.tapes.law path x *
        (if L.trace path = childrenWire (S hN A second) w then
          wireMass Q (L.trace path) (rootWire (S hN A second) w) *
            seedMass (S hN A second) (NativeTargetHash.pack x) (rootWire (S hN A second) w) i
        else 0) := by
  unfold wireRow
  change (∑ z : L.run.Path × PublicTranscript (S hN A second).challenges N,
    if L.trace z.1 ++ exchanges 0 z.2 = w then (rootRun hN A second Q L).law (z,i) else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro path _
  simp only [← finish_eq]
  calc
    _ = ∑ t : PublicTranscript (S hN A second).challenges N, ∑ x : Fin N → Bits (k n),
        L.run.joint L.tapes.law path x * (if L.trace path ++ exchanges 0 t = w then
          wireMass Q (L.trace path) (exchanges 0 t) * seedsAt (S hN A second) (NativeTargetHash.pack x) t i else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      erw [root_atoms hN A second Q L path t i]
      by_cases same : L.trace path ++ exchanges 0 t = w
      · simp only [same, ite_true, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      · simp [same]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [finish, Finset.mul_sum]

end Root

section PublicFirst

open TwoPhaseCommitment TwoPhaseReplay

variable {n d input r₁ r₂ sender receiver : ℕ} {f : Bits n → Bits d} {H : HonestOpening.Primitives}

/-- On an actual public first-phase transcript, the partial public-view map
selects exactly the same rows as equality of their physical wire words. -/
theorem firstPublic_wireRow (Q : ReplyPolicy messages) (T : TreeCode H input r₁ r₂ sender receiver)
    (A : TreeThresholds f (depth n)) (L : LocalRun (input+1) (k n) (firstCoin A))
    (w : ↥(FirstViews T Q)) (i : Bits (input+1)) :
    (∑ z : (firstRoot Q A L).View, if firstPublic Q T A L z = some w then (firstRoot Q A L).law (z,i) else 0) =
      wireRow (Nat.zero_lt_succ _) A false Q L w.val i := by
  unfold wireRow
  apply Finset.sum_congr rfl
  intro z _
  apply ite_cond_congr
  apply propext
  let t := L.trace z.1 ++ exchanges 0 z.2
  change (if seen : t ∈ FirstViews T Q then some ⟨t,seen⟩ else none) = some w ↔ t = w.val
  by_cases seen : t ∈ FirstViews T Q
  · simp only [dite_eq_left seen, Option.some.injEq]
    exact Subtype.ext_iff
  · have miss : t ≠ w.val := fun eq => seen (eq.symm ▸ w.property)
    simp [seen, miss]

end PublicFirst

section CompiledFirst

open RecursiveHiding

variable {n d N : ℕ} {f : Bits n → Bits d} {A : TreeThresholds f (depth n)}
  {normal : output n 0 < n} (hN : 0 < N) (P : RootSchedule A N normal)

private abbrev firstSpec := phaseSpec hN A false

/-- Evaluate a completed first-root row using only the scheduled tapes
and the fixed physical transcript. The final public IH block uses one
fresh padded root seed and the packed outputs of the preceding schedule. -/
def firstRead (x : Fin N → Tape A N normal (depth n))
    (seed : Bits (firstSpec hN (A := A)).seedWidth) (w : Transcript) : Option (Bits N) := do
  let kids ← ScheduleRead.read P.visits x (childrenWire (firstSpec hN (A := A)) w)
  rootRead (firstSpec hN (A := A)) (NativeTargetHash.pack kids) seed (rootWire (firstSpec hN (A := A)) w)

private theorem seedMass_mean (S : NodeSpec) (x : Bits S.inputWidth) (w : Transcript) (i : Bits S.outputWidth) :
    seedMass S x w i = SharedHiding.mean (fun seed => if rootRead S x seed w = some i then (1 : ℝ) else 0) := by
  unfold seedMass SharedHiding.mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun seed _ => by
    by_cases h : rootRead S x seed w = some i <;> simp [h]

/-- The original compiled first-root row at `(wire,index)` is the actual
receiver likelihood times the deterministic compatibility probability over
independent uniform recursive child tapes and the fresh root seed. -/
theorem compiled_first_row (Q : ReplyPolicy messages) (w : Transcript) (i : Bits N) :
    wireRow hN A false Q (P.localRun Q) w i =
      wireMass Q [] w * SharedHiding.mean (fun x : (Fin N → Tape A N normal (depth n)) ×
        Bits (firstSpec hN (A := A)).seedWidth => if firstRead hN P x.1 x.2 w = some i then (1 : ℝ) else 0) := by
  let S := firstSpec hN (A := A)
  let C := P.visits.compile (ReplyTable.ofPolicy Q WireWord.wire) []
  let p := childrenWire S w
  let u := rootWire S w
  let W := wireMass Q p u
  let f := fun y : Fin N → Bits (k n) => W * seedMass S (NativeTargetHash.pack y) u i
  let prior := fun _ : Fin N => baseLaw A N normal (depth n)
  have initial := wireRow_test hN A false Q (P.localRun Q) w i
  have comp : wireRow hN A false Q (P.localRun Q) w i =
      C.test prior (fun seen y => if seen = [] ++ p then f y else 0) := by
    refine initial.trans ?_
    change (∑ v : C.run.Path, ∑ y : Fin N → Bits (k n), C.run.joint prior v y *
      (if C.view v = p then wireMass Q (C.view v) u * seedMass S (NativeTargetHash.pack y) u i else 0)) = _
    unfold Scheduled.Compiled.test
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro y _
    by_cases same : C.view v = p <;> simp [same, f, W]
  have uniform (x : Fin N → Tape A N normal (depth n)) :
      (∏ j, prior j (x j)) = (Fintype.card (Fin N → Tape A N normal (depth n)) : ℝ)⁻¹ := by
    rw [Fintype.card_fun]
    simp [prior, RecursiveTape.baseLaw_uniform]
  have splitWeight : wireMass Q [] w = wireMass Q [] p * W := by
    have same : p ++ u = w := List.take_append_drop _ _
    exact (congrArg (wireMass Q []) same.symm).trans (wireMass_append Q [] p u)
  calc
    _ = C.test prior (fun seen y => if seen = [] ++ p then f y else 0) := comp
    _ = ∑ x : Fin N → Tape A N normal (depth n), (∏ j, prior j (x j)) *
        (wireMass Q [] p * (ScheduleRead.read P.visits x p).elim 0 f) := by
      unfold C
      rw [Scheduled.compile_test]
      apply Finset.sum_congr rfl
      intro x _
      rw [ScheduleRead.replay_wire Q P.visits x [] p f]
    _ = _ := by
      rw [SharedHiding.mean_prod, SharedHiding.mean, Finset.mul_sum, splitWeight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [uniform x]
      cases read : ScheduleRead.read P.visits x p with
      | none =>
        have absent (seed : Bits S.seedWidth) : firstRead hN P x seed w = none := by
          change (ScheduleRead.read P.visits x p).bind
            (fun y => rootRead S (NativeTargetHash.pack y) seed u) = none
          rw [read]
          rfl
        simp [absent, SharedHiding.mean]
      | some y =>
        have known (seed : Bits S.seedWidth) :
            firstRead hN P x seed w = rootRead S (NativeTargetHash.pack y) seed u := by
          change (ScheduleRead.read P.visits x p).bind
            (fun y => rootRead S (NativeTargetHash.pack y) seed u) = _
          rw [read]
          rfl
        simp only [Option.elim, f, known]
        rw [seedMass_mean S]
        ring

end CompiledFirst

end
end OwfCommit.RootWireLaw
