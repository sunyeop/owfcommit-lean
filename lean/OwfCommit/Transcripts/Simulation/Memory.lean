import OwfCommit.Simulation.RetainedFields
import OwfCommit.Quantum.InstrumentComposition

/-!
# A separate classical log for quantum instruments

An update can inspect the observed outcome and the current log value.
The verifier's private register and its reference are inaccessible to the
update. The Kraus index includes the input log value, so merging two
entries adds their weights without interference.
-/

namespace OwfCommit.TranscriptBridge
open ClassicalInteraction Matrix OutputChannel InstrumentComposition
open scoped Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 550000

variable {d m r : ℕ} {Ω : Type} [Fintype Ω]

private def read (d : ℕ) (a : Fin m) := (discard d m).kraus a

private theorem read_mul (d : ℕ) (a b : Fin m) :
    read d a * (read d b)ᴴ = if a = b then 1 else 0 := by
  ext i j : 1
  rw [Matrix.mul_apply]
  change (∑ k : Fin (d*m), (if k = finProdFinEquiv (i,a) then (1 : ℂ) else 0) *
    star (if k = finProdFinEquiv (j,b) then (1 : ℂ) else 0)) = _
  by_cases h : a = b
  · by_cases e : i = j <;> simp [h, e, apply_ite, Matrix.one_apply, Ne.symm]
  · simp [h, Ne.symm h, apply_ite]

private def proj (d r : ℕ) (a : Fin m) := read d a ⊗ₖ (1 : Operator r)

private theorem proj_mul (d r : ℕ) (a b : Fin m) :
    proj d r a * (proj d r b)ᴴ = if a = b then 1 else 0 := by
  rw [proj,proj,Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, read_mul]
  split <;> simp

/-- Initialize the separate register to a classical value. -/
def attach (a : Fin m) (ρ : JointOperator d r) : JointOperator (d*m) r :=
  (proj d r a)ᴴ * ρ * proj d r a

/-- The unnormalized operator associated with a pair of log indices. -/
def sector (a b : Fin m) (σ : JointOperator (d*m) r) : JointOperator d r :=
  proj d r a * σ * (proj d r b)ᴴ

/-- Trace out the log, preserving all private and reference coordinates. -/
def forget (σ : JointOperator (d*m) r) : JointOperator d r := ∑ a : Fin m, sector a a σ

/-- The joint operator is block diagonal in the log register. Each block
may still contain arbitrary private and reference coherences. -/
def ClassicalLog (σ : JointOperator (d*m) r) : Prop :=
  ∀ a b : Fin m, a ≠ b → sector a b σ = 0

theorem sector_attach (a b c : Fin m) (ρ : JointOperator d r) :
    sector a b (attach c ρ) = if a = c ∧ b = c then ρ else 0 := by
  rw [sector,attach,← Matrix.mul_assoc,← Matrix.mul_assoc,proj_mul,Matrix.mul_assoc,
    proj_mul]
  by_cases h : a = c <;> by_cases k : b = c <;> simp [h,k,Ne.symm]

@[simp] theorem forget_attach (a : Fin m) (ρ : JointOperator d r) :
    forget (attach a ρ) = ρ := by
  simp [forget,sector_attach]

theorem attach_pos (a : Fin m) {ρ : JointOperator d r} (h : ρ.PosSemidef) :
    (attach a ρ).PosSemidef := h.conjTranspose_mul_mul_same _

@[simp] theorem attach_trace (a : Fin m) (ρ : JointOperator d r) :
    (attach a ρ).trace = ρ.trace := by
  rw [attach, Matrix.trace_mul_cycle, proj_mul, ite_eq_left rfl, Matrix.one_mul]

theorem sector_entry (a b : Fin m) (σ : JointOperator (d*m) r) (i j : Fin d) (u v : Fin r) :
    sector a b σ (i,u) (j,v) =
      σ (finProdFinEquiv (i,a),u) (finProdFinEquiv (j,b),v) := by
  have p (a : Fin m) (i : Fin d) (u : Fin r) (t : Fin (d*m) × Fin r) :
      proj d r a (i,u) t = if t = (finProdFinEquiv (i,a),u) then 1 else 0 := by
    rcases t with ⟨k,w⟩
    change (if k = finProdFinEquiv (i,a) then (1 : ℂ) else 0) * (1 : Operator r) u w = _
    by_cases h : k = finProdFinEquiv (i,a) <;> simp [h,Matrix.one_apply,eq_comm]
  have row (k : Fin (d*m) × Fin r) :
      (proj d r a * σ) (i,u) k = σ (finProdFinEquiv (i,a),u) k := by
    simp [Matrix.mul_apply,p,ite_mul]
  rw [sector,Matrix.mul_apply]
  simp [row, Matrix.conjTranspose_apply, p, apply_ite]

theorem forget_discard (σ : JointOperator (d*m) r) :
    jointToOperator (forget σ) =
      (CompiledViews.withReference (discard d m) r).apply (jointToOperator σ) := by
  ext x y : 1
  obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [RetainedView.discard_entry]
  simp only [jointToOperator, Matrix.submatrix_apply, Equiv.symm_apply_apply, forget,
    Matrix.sum_apply, sector_entry]

theorem forget_sum {ι : Type} (s : Finset ι) (σ : ι → JointOperator (d*m) r) :
    forget (∑ i ∈ s, σ i) = ∑ i ∈ s, forget (σ i) := by
  simp only [forget,sector,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

@[simp] theorem forget_zero : forget (0 : JointOperator (d*m) r) = (0 : JointOperator d r) := by
  simp [forget,sector]

theorem forget_smul (t : ℝ) (σ : JointOperator (d*m) r) :
    forget (t • σ) = t • forget σ := by
  simp only [forget,sector,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

private def writeK (δ : Ω → Fin m → Fin m) (I : Instrument Ω d)
    (o : Ω) (a : Fin m) (j : Fin (I.rank o)) : Operator (d*m) :=
  (read d (δ o a))ᴴ * I.kraus o j * read d a

private theorem writeK_norm (δ : Ω → Fin m → Fin m) (I : Instrument Ω d)
    (o : Ω) (a : Fin m) (j : Fin (I.rank o)) :
    (writeK δ I o a j)ᴴ * writeK δ I o a j =
      (read d a)ᴴ * ((I.kraus o j)ᴴ * I.kraus o j) * read d a := by
  let K := I.kraus o j
  let R := read d a
  let U := read d (δ o a)
  have UU : U * Uᴴ = 1 := by simp [U,read_mul]
  change (Uᴴ * K * R)ᴴ * (Uᴴ * K * R) = Rᴴ * (Kᴴ * K) * R
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, UU, Matrix.one_mul]

private theorem sum_pairs {s : ℕ} {E : Type} [AddCommMonoid E]
    (f : Fin m → Fin s → E) :
    (∑ i : Fin (m*s), f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      ∑ a, ∑ j, f a j := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]

/-- Run the private instrument and update the separate log from the
observed outcome. The update may discard information. -/
def monitor (δ : Ω → Fin m → Fin m) (I : Instrument Ω d) : Instrument Ω (d*m) where
  rank o := m * I.rank o
  kraus o i := writeK δ I o (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  complete := by
    simp_rw [writeK_norm]
    have pair (o : Ω) := sum_pairs (fun (a : Fin m) (j : Fin (I.rank o)) =>
      (read d a)ᴴ * ((I.kraus o j)ᴴ * I.kraus o j) * read d a)
    simp_rw [pair]
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, I.complete, Matrix.mul_one]
    exact (discard d m).complete

private theorem writeK_apply (δ : Ω → Fin m → Fin m) (I : Instrument Ω d)
    (o : Ω) (a : Fin m) (j : Fin (I.rank o)) (σ : JointOperator (d*m) r) :
    let K := extendReference (d*m) r (writeK δ I o a j)
    let L := extendReference d r (I.kraus o j)
    K * σ * Kᴴ = attach (δ o a) (L * sector a a σ * Lᴴ) := by
  have lift : extendReference (d*m) r (writeK δ I o a j) =
      (proj d r (δ o a))ᴴ * extendReference d r (I.kraus o j) * proj d r a := by
    change writeK δ I o a j ⊗ₖ (1 : Operator r) =
      (proj d r (δ o a))ᴴ * (I.kraus o j ⊗ₖ (1 : Operator r)) * proj d r a
    rw [proj,proj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rfl
  simp only [lift,attach,sector,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Sum the unnormalized branches for the input log values, including
separate contributions from values mapped to the same output. -/
theorem monitor_branch (δ : Ω → Fin m → Fin m) (I : Instrument Ω d)
    (o : Ω) (σ : JointOperator (d*m) r) :
    (monitor δ I).branch o σ =
      ∑ a : Fin m, attach (δ o a) (I.branch o (sector a a σ)) := by
  let K (a : Fin m) (j : Fin (I.rank o)) := extendReference (d*m) r (writeK δ I o a j)
  let f (a : Fin m) (j : Fin (I.rank o)) := K a j * σ * (K a j)ᴴ
  change (∑ i : Fin (m * I.rank o), f (finProdFinEquiv.symm i).1
    (finProdFinEquiv.symm i).2) = _
  rw [sum_pairs f]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f,K,writeK_apply, Instrument.branch, attach, Matrix.mul_sum, Matrix.sum_mul]

theorem monitor_attach (δ : Ω → Fin m → Fin m) (I : Instrument Ω d)
    (o : Ω) (a : Fin m) (ρ : JointOperator d r) :
    (monitor δ I).branch o (attach a ρ) = attach (δ o a) (I.branch o ρ) := by
  rw [monitor_branch, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [sector_attach]
  · intro b _ ne
    rw [sector_attach, ite_eq_right (fun h => ne h.1)]
    simp [attach]

/-- Discarding the log commutes with each outcome of the monitored
instrument, even if the input log is correlated with private memory. -/
theorem forget_monitor (δ : Ω → Fin m → Fin m) (I : Instrument Ω d)
    (o : Ω) (σ : JointOperator (d*m) r) :
    forget ((monitor δ I).branch o σ) = I.branch o (forget σ) := by
  rw [monitor_branch,forget_sum]
  simp only [forget_attach]
  exact (branch_sum I o _ _).symm

theorem monitor_classical (δ : Ω → Fin m → Fin m) (I : Instrument Ω d)
    (o : Ω) (σ : JointOperator (d*m) r) : ClassicalLog ((monitor δ I).branch o σ) := by
  intro a b h
  rw [monitor_branch]
  have sectors {ι : Type} [Fintype ι] (f : ι → JointOperator (d*m) r) :
      sector a b (∑ i, f i) = ∑ i, sector a b (f i) := by
    simp only [sector,Matrix.mul_sum,Matrix.sum_mul]
  rw [sectors]
  apply Finset.sum_eq_zero
  intro c _
  rw [sector_attach, ite_eq_right (fun e => h (e.1.trans e.2.symm))]

theorem classical_sum {ι : Type} (s : Finset ι) (f : ι → JointOperator (d*m) r)
    (h : ∀ i, ClassicalLog (f i)) : ClassicalLog (∑ i ∈ s, f i) := by
  intro a b ne
  change proj d r a * _ * (proj d r b)ᴴ = 0
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_eq_zero fun i _ => h i a b ne

end
end OwfCommit.TranscriptBridge
