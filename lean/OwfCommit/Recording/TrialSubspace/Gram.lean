import OwfCommit.Recording.TrialSubspace.Surround

/-! A read that depends on the trial record alone commutes with
operators on the sender. Compute all four contractions against the blank
and coherent record columns. -/
namespace OwfCommit.TrialSubspace.Bank

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open HeavyWorkspaceSender (Layout instrument)
open InstrumentDilation (embed workspace)
open TrialDilation (readLabel)
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

variable {d w : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]

open private OwfCommit.OutputChannel.discardKraus from OwfCommit.Quantum.OutputChannel

variable (J : Instrument X d)

def col (b : Bool) : Matrix (Fin (localDim J)) (Fin d) ℂ :=
  if b then embed J else init J

def data (A : Operator d) : Operator (localDim J) := extend (workspace J) A

def label (f : Option X → Z) := f ∘ readLabel J

def mask (f : Option X → Z) (z : Z) : Operator (localDim J) :=
  OwfCommit.GroupedRepair.select (label J f) z

private def branch (b : Bool) (o : InstrumentDilation.Record J) : Operator d :=
  match o with
  | none => if b then 0 else 1
  | some r => if b then J.kraus r.1 r.2 else 0

private def name (o : InstrumentDilation.Record J) : Option X := o.map Sigma.fst

private abbrev row (o : InstrumentDilation.Record J) :=
  (OutputChannel.discard d (workspace J)).kraus (InstrumentDilation.index J o)

private theorem col_entry (b : Bool) (o : InstrumentDilation.Record J) (i j : Fin d) :
    col J b (InstrumentDilation.coordinate J (i,o)) j = branch J b o i j := by
  cases b with
  | true => cases o <;> simp [col, branch]
  | false =>
    have entry :
        init J (InstrumentDilation.coordinate J (i,o)) j =
          if i = j ∧ o = none then 1 else 0 := by
      change (if finProdFinEquiv (i,InstrumentDilation.index J o) =
          finProdFinEquiv (j,InstrumentDilation.index J none) then (1 : ℂ) else 0) = _
      simp
    cases o <;> simp_all [col, branch, Matrix.one_apply]

private theorem slice {m : ℕ} (M : Matrix (Fin (localDim J)) (Fin m) ℂ)
    (o : InstrumentDilation.Record J) (i : Fin d) (j : Fin m) :
    (row J o * M) i j = M (InstrumentDilation.coordinate J (i,o)) j := by
  rw [Matrix.mul_apply]
  simp only [row, OutputChannel.discard, OwfCommit.OutputChannel.discardKraus, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem row_col (o : InstrumentDilation.Record J) (b : Bool) :
    row J o * col J b = branch J b o := by
  ext i j : 1
  rw [slice, col_entry]

omit [Fintype Z] in
private theorem row_mask (f : Option X → Z) (z : Z) (o : InstrumentDilation.Record J)
    (b : Bool) :
    row J o * (mask J f z * col J b) =
      if f (name J o) = z then branch J b o else 0 := by
  ext i j : 1
  rw [slice, mask, OwfCommit.GroupedRepair.select, Matrix.diagonal_mul, col_entry]
  have h : label J f (InstrumentDilation.coordinate J (i,o)) = f (name J o) := by
    simp [label, readLabel, name]
  rw [h]
  split <;> simp

omit [Fintype Z] in
theorem contraction (f : Option X → Z) (z : Z) (A : Operator d) (b c : Bool) :
    (col J b)ᴴ * data J A * mask J f z * col J c =
      if b then
        if c then ipull J (fun x => if f (some x) = z then A else 0) else 0
      else if c then 0 else if f none = z then A else 0 := by
  let C := OutputChannel.discard d (workspace J)
  calc
    _ = ∑ i : Fin (workspace J), (C.kraus i * col J b)ᴴ * A *
          (C.kraus i * (mask J f z * col J c)) := by
      rw [data, ← discard_pull]
      simp only [C, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rfl
    _ = ∑ o, (branch J b o)ᴴ * A *
          (if f (name J o) = z then branch J c o else 0) := by
      rw [← Equiv.sum_comp (InstrumentDilation.index J)]
      apply Finset.sum_congr rfl
      intro o _
      change (row J o * _)ᴴ * A * (row J o * _) = _
      rw [row_col, row_mask]
    _ = _ := by
      rw [Fintype.sum_option, Fintype.sum_sigma]
      cases b <;> cases c <;> simp [name, branch, ipull, mul_ite, ite_mul]

theorem data_mul (A B : Operator d) :
    data J A * data J B = data J (A*B) :=
  (Layout.extend_mul (localLayout J) (localLayout J) (localLayout J) A B).symm

theorem data_one : data J (1 : Operator d) = 1 :=
  Layout.extend_one (localLayout J)

omit [Fintype Z] in
theorem commute (f : Option X → Z) (z : Z) (A : Operator d) :
    mask J f z * data J A = data J A * mask J f z := by
  ext i j : 1
  obtain ⟨⟨a,o⟩,rfl⟩ := (InstrumentDilation.coordinate J).surjective i
  obtain ⟨⟨b,r⟩,rfl⟩ := (InstrumentDilation.coordinate J).surjective j
  have entry :
      data J A (InstrumentDilation.coordinate J (a,o)) (InstrumentDilation.coordinate J (b,r)) =
        if InstrumentDilation.index J o = InstrumentDilation.index J r then A a b else 0 :=
    Layout.extend_entry (localLayout J) (localLayout J) A a b _ _
  rw [mask, OwfCommit.GroupedRepair.select, Matrix.diagonal_mul, Matrix.mul_diagonal, entry]
  by_cases h : o = r <;> simp [h, label, readLabel, mul_comm]

omit [Fintype Z] in
theorem orthogonal (f : Option X → Z) (z q : Z) :
    mask J f z * mask J f q = if z = q then mask J f z else 0 := by
  unfold mask OwfCommit.GroupedRepair.select
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : z = q
  · subst q
    simp
  · rw [ite_eq_right h, ← Matrix.diagonal_zero]
    congr 1
    funext i
    split_ifs <;> simp_all

theorem total (f : Option X → Z) : ∑ z, mask J f z = 1 := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply, mask, OwfCommit.GroupedRepair.select]
  · simp [Matrix.sum_apply, mask, OwfCommit.GroupedRepair.select,
      Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

end
end OwfCommit.TrialSubspace.Bank
