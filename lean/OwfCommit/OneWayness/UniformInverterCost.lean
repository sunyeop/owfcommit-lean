import OwfCommit.Protocol.Traffic.UniformHonestIH
import OwfCommit.Extraction.CHV.OperationalPooledCHV

/-! The pooled inverter's public copy selector and the challenge-dependent
source tag use their real tapes and native padded Toeplitz kernel. -/
namespace OwfCommit.UniformInverterCost

open PublicHashKey NativeSourceInversion ThresholdParameters PendingSelection
open UniformHonestIH
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.HonestTapeCost.Poly OwfCommit.HonestTapeCost.Poly.mono
  OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.pow OwfCommit.HonestTapeCost.Poly.constant from OwfCommit.Trees.HonestTapeCost

private abbrev Poly := OwfCommit.HonestTapeCost.Poly

section Tag

variable {n d contexts : ℕ} (cut : Fin contexts → Fin n) (law : PMF (Fin contexts))
private abbrev S := TreeSourceExtraction.schedule (d := d) cut law

/-- Compute the selected context's real source tag from the challenge
image, using one evaluation of the metered padded Toeplitz hash. -/
def sourceTag (i : Fin contexts) (seed : (S (d := d) cut law).Seed i) (y : Bits d) :
    Metered ((S (d := d) cut law).Tag i) :=
  UniformHonestIH.hash seed (SourceHiding.paddedValue n d y)

@[simp] theorem sourceTag_result (i : Fin contexts) (seed : (S (d := d) cut law).Seed i) (y : Bits d) :
    (sourceTag cut law i seed y).result = (S (d := d) cut law).label i seed y :=
  UniformHonestIH.hash_result _ _

@[simp] theorem sourceTag_gates (i : Fin contexts) (seed : (S (d := d) cut law).Seed i) (y : Bits d) :
    (sourceTag cut law i seed y).gates = TreeSourceExtraction.tagWidth cut i * (2*inputWidth n d+1) :=
  UniformHonestIH.hash_gates _ _

/-- The controller keeps the original context draw and independent
seed draw, then computes its challenge tag before invoking the extractor. -/
def challenge {Y : Type} (extract : (i : Fin contexts) → (S (d := d) cut law).Seed i → (S (d := d) cut law).Tag i → PMF Y)
    (y : Bits d) : PMF Y :=
  law.bind fun i => (PMF.uniformOfFintype ((S (d := d) cut law).Seed i)).bind fun seed =>
    extract i seed (sourceTag cut law i seed y).result

theorem challenge_eq {Y : Type} (extract : (i : Fin contexts) → (S (d := d) cut law).Seed i → (S (d := d) cut law).Tag i → PMF Y)
    (y : Bits d) :
    challenge cut law extract y = (S (d := d) cut law).contextLaw.bind fun i =>
      (PMF.uniformOfFintype ((S (d := d) cut law).Seed i)).bind fun seed => extract i seed ((S (d := d) cut law).label i seed y) := by
  simp only [challenge,sourceTag_result]
  rfl

/-- After attaching the actual extractor, the controller realizes the
inversion law of the native source family. -/
theorem challenge_family_eq (f : Bits n → Bits d) {range : ℕ}
    (fp : Fingerprints d range) (readout : TreeSourceExtraction.Readout cut law f fp) (y : Bits d) :
    challenge cut law
      (fun i seed tag => (TreeSourceExtraction.family cut law f fp readout).extract ⟨i,seed,tag⟩) y =
      (TreeSourceExtraction.family cut law f fp readout).transfer.inverterLaw y := by
  exact challenge_eq cut law _ y

theorem tagWidth_le (i : Fin contexts) : TreeSourceExtraction.tagWidth cut i ≤ n :=
  (Nat.sub_le ..).trans (Nat.succ_le_of_lt (cut i).isLt)

theorem seedWidth_le (normal : output n 0 < n) (i : Fin contexts) :
    (S (d := d) cut law).seedWidth i ≤ 7*inputWidth n d :=
  (Nat.sub_le ..).trans_eq (TreeSourceExtraction.labelWidth_eq n d normal)

theorem sourceTag_bound (i : Fin contexts) (seed : (S (d := d) cut law).Seed i) (y : Bits d) :
    (sourceTag cut law i seed y).gates ≤ n*(2*inputWidth n d+1) := by
  rw [sourceTag_gates]
  exact Nat.mul_le_mul_right _ (tagWidth_le cut i)

end Tag

section Pool

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev J (n : ℕ) := (A I f).componentsPred n+1
private abbrev R (n : ℕ) := (A I f).repetitionsPred n+1

private def decode {l : ℕ} (bits : Bits (Nat.clog 2 l)) : Option (Fin l) :=
  decodePosition l (PermutationDecoder.binary _ bits)

/-- The two tape draws and rejection of padded positions are precisely
the public pooled selector, including its abort atom. -/
theorem pooled_from_bits (localRead : (n : ℕ) → HeavyPooledInversion.Local I f n)
    (n : ℕ) (y : Bits (d n)) :
    HeavyPooledInversion.pooled I f localRead n y =
      (PMF.uniformOfFintype (Bits (Nat.clog 2 (J I f n)))).bind fun a =>
        (decode a).elim (PMF.pure none) (fun c =>
          (PMF.uniformOfFintype (Bits (Nat.clog 2 (R I f n)))).bind fun b =>
            (decode b).elim (PMF.pure none) (fun j => localRead n c j y)) := by
  unfold HeavyPooledInversion.pooled paddedTrial select
  simp only [PMF.bind_map,Function.comp_def,decode]

/-- The exact public binary selector width. -/
def selectorBits (n : ℕ) : ℕ :=
  Nat.clog 2 (J I f n) + Nat.clog 2 (R I f n)

theorem selectorBits_le (n : ℕ) :
    selectorBits I f n ≤ 2 * (A I f).copies.count n := by
  have c : J I f n ≤ (A I f).copies.count n :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have r : R I f n ≤ (A I f).copies.count n :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have logBound (m : ℕ) : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (by
    induction m with
    | zero => decide
    | succ m ih =>
      have positive : 0 < (2 : ℕ)^m := by positivity
      rw [pow_succ]
      omega)
  unfold selectorBits
  exact (Nat.add_le_add ((logBound _).trans c) ((logBound _).trans r)).trans_eq
    (Nat.two_mul _).symm

open private OwfCommit.HeavyPairExtraction.bucket from OwfCommit.Recording.HeavySources.PairExtraction

variable {n : ℕ} (normal : (A I f).normal n = true)
  (copy : Fin ((A I f).copies.count n)) {contexts : ℕ} (law : PMF (Fin contexts))

private abbrev bucketAt := OwfCommit.HeavyPairExtraction.bucket (contexts := contexts) I f n normal copy
private abbrev ScheduleAt := S (d := d n) (bucketAt I f normal copy (contexts := contexts)) law

/-- Uniform in the actual normal copy, its context, and every native seed:
the controller consumes only its public selector and native seed widths
and computes the tag with one padded Toeplitz evaluation. -/
theorem controller_bound (i : Fin contexts) (seed : (ScheduleAt I f normal copy law).Seed i) (y : Bits (d n)) :
    selectorBits I f n + (ScheduleAt I f normal copy law).seedWidth i ≤
        2*(A I f).copies.count n + 7*inputWidth n (d n) ∧
      (sourceTag (bucketAt I f normal copy) law i seed y).gates ≤ n*(2*inputWidth n (d n)+1) := by
  exact ⟨Nat.add_le_add (selectorBits_le I f n)
    (seedWidth_le (d := d n) (bucketAt I f normal copy) law ((ProtocolGrid.normal_iff I.wire f n).mp normal) i),
    sourceTag_bound (bucketAt I f normal copy) law i seed y⟩

/-- The relative controller work is polynomial in the public length under
the standard image-width and target-hash input-width assumptions. Context
sampling and quantum extraction are independent supplied programs. -/
theorem controllerPolynomial
    (hash : Poly F.input) (image : Poly d) :
    Poly (fun n => 2*(A I f).copies.count n + 7*inputWidth n (d n) + n*(2*inputWidth n (d n)+1)) := by
  let add := @OwfCommit.HonestTapeCost.Poly.add
  let mul := @OwfCommit.HonestTapeCost.Poly.mul
  let pow := @OwfCommit.HonestTapeCost.Poly.pow
  let mono := @OwfCommit.HonestTapeCost.Poly.mono
  let constant := OwfCommit.HonestTapeCost.Poly.constant
  have base : Poly (fun n => n+1) := ⟨1,1,by simp⟩
  have len : Poly (fun n => n) := mono base Nat.le_succ
  have width : Poly (fun n => inputWidth n (d n)) := mono (add len image) fun n => by
    unfold inputWidth
    omega
  have root : Poly F.width := mono (mul len hash) fun n =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses n))
  have copies : Poly (fun n => (A I f).copies.count n) := mono
    (mul (mul (constant 8) (pow base 6)) (add root (constant 1))) (ProtocolGrid.copiesBound I.wire f)
  exact add (add (mul (constant 2) copies) (mul (constant 7) width))
    (mul len (add (mul (constant 2) width) (constant 1)))

end Pool

end
end OwfCommit.UniformInverterCost
