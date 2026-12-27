import OwfCommit.Arguments.Implementation.Code

/-! Padding a source uses the same environment slices. Its only input column
is the zero basis vector in the original and the extra registers. -/
namespace OwfCommit.ArgumentImplementationSeed

open ClassicalInteraction Matrix ProverInstruments
open ArgumentImplementationCode
open ArgumentImplementationPad
open SenderMachine (initializeSource initializeSource_target)
open GateOpening (inputBlank)
open MeasuredGateError (kraus)
open ProverResponseLaw (insert)
open SharedOpening (Word)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

open private OwfCommit.SenderMachine.prepare_eq from OwfCommit.Model.SenderMachine
open private OwfCommit.OpeningCommonLayoutPadding.inner_product from OwfCommit.Opening.OpeningCommonLayoutPadding
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

def zero (p : ℕ) : Fin 1 ↪ Fin (2^p) := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩

theorem zero_matrix (p k : ℕ) : matrix p k * insert (zero p) = insert (zero (p+k)) := by
  have eq : position p k 0 = 0 := by
    change CHVStartupWirePadding.pairBasis p k (0,0) = 0
    rw [← OwfCommit.OpeningCommonLayoutPadding.inner_product]
    apply Fin.ext
    change 0+2^k*0 = 0
    simp
  ext i j : 1
  rw [Matrix.mul_apply]
  simp [matrix,ProverResponseLaw.insert,zero,mul_ite,eq]

variable {p : ℕ} (W : Word (2^p) (2^p)) (k : ℕ)

theorem columns :
    (initializeSource ⟨p,W⟩).sourceColumns = W.columns * insert (zero p) := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp [ProverResponseLaw.insert,zero,mul_ite]
  unfold GateOpening.Initialized.sourceColumns Word.columns MeasuredGateError.initialized
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.multiply_insert]
  rfl

def slice (i : Fin (2^W.env)) := kraus (2^p) (2^W.env) W.columns i * insert (zero p)

def start := InverterGateError.evolve
  (initializeSource ⟨p,W⟩).prepare.actual inputBlank

theorem density :
    (start W).density = ∑ i, slice W i * inputBlank.density * (slice W i)ᴴ := by
  unfold start
  rw [← OwfCommit.SenderMachine.prepare_eq _ (initializeSource_target _)]
  change (∑ i : Fin (2^W.env), kraus (2^p) (2^W.env) (initializeSource ⟨p,W⟩).sourceColumns i *
    inputBlank.density * (kraus (2^p) (2^W.env) (initializeSource ⟨p,W⟩).sourceColumns i)ᴴ) = _
  simp only [columns,slice,kraus,Matrix.mul_assoc]

theorem slice_eq (blank : Correct W) (i : Fin (2^W.env)) :
    slice (widen W k) i = matrix p k * slice W i := by
  rw [slice,slice,← zero_matrix,← Matrix.mul_assoc,intertwines W k blank,Matrix.mul_assoc]

private theorem state_eq {d : ℕ} {ρ σ : State d} (h : ρ.density = σ.density) : ρ = σ := by
  cases ρ
  cases σ
  congr

theorem start_eq (blank : Correct W) : start (widen W k) = extend p k (start W) := by
  apply state_eq
  change _ = matrix p k * (start W).density * (matrix p k)ᴴ
  rw [density,density,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [slice_eq W k blank]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

def pad (B : Block p) (k : ℕ) : Block (p+k) :=
  ⟨B.env,(block B.word k).forward⟩

def add (B : Boot p) (k : ℕ) : Boot (p+k) :=
  ⟨pad B.seed k,pad B.first k,B.reply⟩

theorem run (B : Boot p) (k : ℕ) :
    (add B k).run = B.run.map (Option.map fun (m,c,σ) => (m,c,extend p k σ)) := by
  change ((widen B.first.word k).record (fun i => SharedOpening.decodeReport (B.reply i))).run
    (start (widen B.seed.word k)) = _
  rw [start_eq B.seed.word k (fun _ => rfl)]
  exact run_exact B.first.word k (fun _ => rfl) _ _

end
end OwfCommit.ArgumentImplementationSeed
