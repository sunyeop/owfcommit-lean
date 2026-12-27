import OwfCommit.Recording.Coverage.PendingCollision

/-! A uniform binary repetition choice, with ordinary failure on padding, in
the first stage of the native pending collision game. -/
namespace OwfCommit.PendingSelection

open CompilerTarget NativeSenderOpening PublicHashKey PrivateStopping RecorderInstrument
open scoped Classical ENNReal
noncomputable section

/-- Number of positions representable by the selector's binary tape. -/
abbrev padded (J : ℕ) : ℕ := 2 ^ Nat.clog 2 J

theorem le_padded (J : ℕ) : J ≤ padded J := Nat.le_pow_clog (by decide : 1 < 2) J

private instance positivePadded (J : ℕ) : NeZero (padded J) :=
  ⟨pow_ne_zero _ (by decide)⟩

/-- Positions outside the genuine repetition range are padding. -/
def decodePosition (J : ℕ) (p : Fin (padded J)) : Option (Fin J) :=
  if h : p.val < J then some ⟨p.val,h⟩ else none

/-- Sample exactly `clog 2 J` fair bits for the repetition choice. -/
def select (J : ℕ) : PMF (Option (Fin J)) :=
  (PMF.uniformOfFintype (Bits (Nat.clog 2 J))).map
    (decodePosition J ∘ PermutationDecoder.binary (Nat.clog 2 J))

theorem select_uniform (J : ℕ) : select J =
    (PMF.uniformOfFintype (Fin (padded J))).map (decodePosition J) := by
  unfold select
  rw [← PMF.map_comp]
  exact congrArg (PMF.map (decodePosition J)) (PermutationDecoder.map_uniform (PermutationDecoder.binary _))

private theorem sum_decode {V : Type} [AddCommMonoid V] {J : ℕ} (value : Fin J → V) :
    (∑ p : Fin (padded J), (decodePosition J p).elim 0 value) = ∑ j, value j := by
  let E : Fin J ↪ Fin (padded J) := Fin.castLEEmb (le_padded J)
  have covers : ∀ p : Fin (padded J), p.val < J → p ∈ Finset.univ.map E := by
    intro p inside
    exact Finset.mem_map.mpr ⟨⟨p.val,inside⟩,Finset.mem_univ _,Fin.ext rfl⟩
  calc
    _ = ∑ p ∈ Finset.univ.map E, (decodePosition J p).elim 0 value := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ outside
      rw [decodePosition,dite_eq_right (fun inside => outside (covers p inside))]
      rfl
    _ = ∑ j : Fin J, (decodePosition J (E j)).elim 0 value := Finset.sum_map _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp [E,decodePosition,Fin.castLEEmb,j.isLt]

/-- Run a chosen repetition with its ordinary success and abort outcomes. -/
def paddedTrial {Y : Type} {J : ℕ} (padding : Y) (trial : Fin J → PMF Y) : PMF Y :=
  (select J).bind fun j => j.elim (PMF.pure padding) trial

/-- Exact normalization for any outcome that padding cannot produce. -/
theorem paddedTrial_mass {Y : Type} {J : ℕ} (padding y : Y) (different : y ≠ padding)
    (trial : Fin J → PMF Y) :
    (∑ j, (trial j y).toReal) = (padded J : ℝ) * (paddedTrial padding trial y).toReal := by
  unfold paddedTrial
  rw [select_uniform,PMF.bind_map,PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,← Finset.mul_sum,Function.comp_apply]
    have scores (p : Fin (padded J)) :
        (((decodePosition J p).elim (PMF.pure padding) trial) y).toReal =
          (decodePosition J p).elim 0 (fun j => (trial j y).toReal) := by
      cases decodePosition J p <;> simp [PMF.pure_apply,different]
    simp_rw [scores]
    rw [sum_decode,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne (padded J)))]
  · exact fun p _ => ENNReal.mul_ne_top ((PMF.uniformOfFintype (Fin (padded J))).apply_ne_top _) (_root_.PMF.apply_ne_top _ _)

/-- Padding has the same meaning before and after score readout. -/
theorem paddedTrial_map {Y Z : Type} {J : ℕ} (padding : Y) (trial : Fin J → PMF Y) (f : Y → Z) :
    (paddedTrial padding trial).map f = paddedTrial (f padding) (fun j => (trial j).map f) := by
  simp only [paddedTrial,PMF.map_bind]
  congr 1
  funext j
  cases j <;> simp [PMF.pure_map]

/-- A padded forced-word trial keeps the exact sum of fresh-word success
probabilities after multiplying by the padded repetition count. -/
theorem paddedTrial_success {Y : Type} {J : ℕ} (trial : Fin J → PMF (Option Y)) :
    (∑ j, (((trial j).map Option.isSome) true).toReal) =
      (padded J : ℝ) * ((((paddedTrial none trial).map Option.isSome) true).toReal) := by
  rw [paddedTrial_map]
  exact paddedTrial_mass false true (by decide) _

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev S := ProtocolGrid.schedule I.wire f
variable (n : ℕ) (component : Fin ((S I f).componentsPred n+1))
private abbrev repetitions := (S I f).repetitionsPred n+1

/-- A repetition in the chosen threshold component determines one scheduled copy. -/
def copy (j : Fin (repetitions I f n)) : Fin ((S I f).copies.count n) :=
  ((S I f).copies.pair n).symm (component,j)

theorem copy_active (j : Fin (repetitions I f n)) :
    componentActive (S I f) n component (copy I f n component j) = true := by
  simp [componentActive,copy]
  rfl

variable (C : Circuit) (R : PublicStop.Rule) {W : ℕ} [NeZero W]
  {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y]
  (plan : Fin ((S I f).copies.count n) → Transcript → C.Control → Plan Ω E Y C.memory)
  (decode : Y → Option (Bits (F.width n)))

private abbrev active := componentActive (S I f) n component

/-- Save the real repetition together with its own pending-stage memory. -/
abbrev Memory := Option (Σ j : Fin (repetitions I f n),
  PendingCollision.Memory I f C n (copy I f n component j) plan decode (active I f n component) (W := W))

variable (dummy : Bits (F.width n))

/-- Sample the repetition and the pending slot before the challenge.
A padding position announces the dummy and saves a failure marker. -/
def first : PMF (Bits (F.width n) × Memory I f n component C plan decode (W := W)) :=
  (select (repetitions I f n)).bind fun
    | none => PMF.pure (dummy,none)
    | some j =>
      (PendingCollision.first I f C R n (copy I f n component j) dummy plan decode
        (active I f n component) (W := W)).map fun out => (out.1,some ⟨j,out.2⟩)

variable (negate : Bool) (L : InstrumentReflection.Implementation C) (positive : 1 ≤ n)

/-- Resume precisely the saved copy on the supplied native key. -/
def second (key : Index.Keys F n) (a : Bits (F.width n)) :
    Memory I f n component C plan decode (W := W) → PMF (Option (Bits (F.width n)))
  | none => PMF.pure none
  | some ⟨j,m⟩ => PendingCollision.second I f C R n (copy I f n component j) negate L positive
      plan decode (active I f n component) key a m

def experiment : PMF Bool :=
  (first I f n component C R plan decode dummy (W := W)).bind fun am =>
    (Index.keys F n).bind fun key =>
      (second I f n component C R plan decode negate L positive key am.1 am.2).map
        (accepts (F.shiftedHash n key) am.1)

private abbrev trials (j : Fin (repetitions I f n)) : PMF Bool :=
  PendingCollision.experiment I f C R n (copy I f n component j) negate L dummy positive plan decode
    (active I f n component) (W := W)

/-- The single two-stage experiment gives each real copy its own full trial,
with all padding positions contributing rejection. -/
theorem experiment_mixture : experiment I f n component C R plan decode dummy negate L positive (W := W) =
    paddedTrial false (trials I f n component C R plan decode dummy negate L positive (W := W)) := by
  unfold experiment first paddedTrial
  rw [PMF.bind_bind]
  congr 1
  funext j
  cases j with
  | none => simp [second,PMF.pure_bind,PMF.pure_map,accepts,PMF.bind_const]
  | some j => simp only [PMF.bind_map]; rfl

theorem experiment_sum :
    (∑ j : Fin (repetitions I f n),
      (PendingCollision.experiment I f C R n (copy I f n component j) negate L dummy positive plan decode
        (active I f n component) (W := W) true).toReal) =
      (padded (repetitions I f n) : ℝ) *
        (experiment I f n component C R plan decode dummy negate L positive (W := W) true).toReal := by
  rw [experiment_mixture I f n component C R plan decode dummy negate L positive]
  exact paddedTrial_mass false true (by decide) _

/-- The exact factor in the first-branch collision term summed over all
repetitions of the chosen threshold component. -/
theorem experiment_weighted_sum :
    (∑ j : Fin (repetitions I f n), (W : ℝ) *
      (PendingCollision.experiment I f C R n (copy I f n component j) negate L dummy positive plan decode
        (active I f n component) (W := W) true).toReal) =
      (padded (repetitions I f n) : ℝ) * (W : ℝ) *
        (experiment I f n component C R plan decode dummy negate L positive (W := W) true).toReal := by
  rw [← Finset.mul_sum, experiment_sum I f n component C R plan decode dummy negate L positive]
  ring

end Native
end
end OwfCommit.PendingSelection
