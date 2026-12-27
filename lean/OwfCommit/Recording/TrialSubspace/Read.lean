import OwfCommit.Recording.TrialSubspace.Surround
import OwfCommit.Circuits.MeasuredPrograms.Local

/-! A reversible basis computation may report a coarse label or transfer
a complete ancillary register to the measured environment. Only columns
on the reachable input basis enter the proof. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasuredProgramLocal (action block)
open SharedOpening (Word)
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair
variable {d D k t w : ℕ} {X Z : Type}

structure Short (k : ℕ) (W : Word D D) : Prop where
  blank : ∀ i, W.blank i = finProdFinEquiv (i,0)
  size : W.env ≤ k
  time : W.gates.length ≤ k

variable (W : Word D D) (h : Short k W) (post : Bits W.env → X)

def step : Run X D k 1 :=
  ⟨action k W post, MeasuredProgramLocal.bounded k W post h.blank h.size h.time⟩

def Reports (a : Fin d ↪ Fin D) (out : Fin d → Fin D) (report : Fin d → Bits W.env) : Prop :=
  ∀ b i x, block W b x (a i) = if x = out i then (if b = report i then 1 else 0) else 0

theorem report_entry (a : Fin d ↪ Fin D) (out : Fin d → Fin D)
    (report : Fin d → Bits W.env) (c : Reports W a out report)
    (E : X → Operator D) (i j : Fin d) :
    eval (step W h post).plan 1 [] E (a i) (a j) =
      if report i = report j then E (post (report i)) (out i) (out j) else 0 := by
  change eval (action k W post) 1 [] E _ _ = _
  rw [MeasuredProgramLocal.apply k W post h.size]
  unfold Reports at c
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, c,
    apply_ite (starRingEnd ℂ), ite_mul, mul_ite]
  by_cases eq : report i = report j
  · simp [eq]
  · simp [eq, Ne.symm eq]

theorem reset_step (e : Fin d ↪ Fin D) (a : Fin (d*w) ↪ Fin D)
    (code : Fin w ↪ Bits W.env)
    (c : Reports W a (fun i => e (finProdFinEquiv.symm i).1)
      (fun i => code (finProdFinEquiv.symm i).2)) :
    Resets e a (step W h (fun _ => ())) := by
  intro E
  ext x y : 1
  obtain ⟨⟨p,i⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨q,j⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [Matrix.submatrix_apply, report_entry W h _ a _ _ c]
  have extentry : extend w ((E ()).submatrix e e) (finProdFinEquiv (p,i)) (finProdFinEquiv (q,j)) =
      if i = j then E () (e p) (e q) else 0 :=
    HeavyWorkspaceSender.Layout.extend_entry
      (HeavyWorkspaceSender.Layout.product d w)
      (HeavyWorkspaceSender.Layout.product d w) ((E ()).submatrix e e) p q i j
  simp [extentry]

variable [Fintype Z] [DecidableEq Z]

def Reads (e : Fin d ↪ Fin D) (read : Fin d → Z) (P : Run Z D k t) : Prop :=
  ∀ E : Z → Operator D, (eval P.plan t [] E).submatrix e e =
    ∑ z, (OwfCommit.GroupedRepair.select read z)ᴴ * (E z).submatrix e e *
      OwfCommit.GroupedRepair.select read z

theorem read_step (e : Fin d ↪ Fin D) (read : Fin d → Z)
    (code : Z ↪ Bits W.env) (decode : Bits W.env → Z)
    (back : ∀ z, decode (code z) = z) (c : Reports W e e (code ∘ read)) :
    Reads e read (step W h decode) := by
  intro E
  ext i j : 1
  rw [Matrix.submatrix_apply, report_entry W h _ e _ _ c]
  simp only [Matrix.sum_apply, OwfCommit.GroupedRepair.select,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.submatrix_apply, Function.comp_apply, back]
  rw [Finset.sum_eq_single (read i)]
  · by_cases eq : read i = read j
    · simp [eq]
    · simp [eq, Ne.symm eq]
  · intro z _ ne
    simp [Ne.symm ne]
  · simp

end
end OwfCommit.TrialSubspace
