import OwfCommit.Circuits.Gates.GateStream

/-! Exact controlled Hadamard on two arbitrary distinct addressed wires. -/
namespace OwfCommit.OpeningControlledGateHadamard

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open SZKPhaseAngles

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev Word (q : ℕ) := List (Step gates (2^q))

private def rotate {q : ℕ} (t : Fin q) (inverse : Bool) : Word q :=
  [stepOf (.t t) true,stepOf (.t t) true,stepOf (.h t) inverse,stepOf (.t t) inverse,
    stepOf (.h t) inverse,stepOf (.t t),stepOf (.t t)]

/-- Conjugate controlled Z by the addressed Y rotation through π/4. -/
def word {q : ℕ} (c t : Fin q) (ct : c ≠ t) : Word q :=
  rotate t true ++ [stepOf (.h t),stepOf (.cnot c t ct),stepOf (.h t)] ++ rotate t false

@[simp] theorem word_length {q : ℕ} (c t : Fin q) (ct : c ≠ t) :
    (word c t ct).length = 17 := rfl

def raw {q : ℕ} (c t : Fin q) (ct : c ≠ t) : List RawStep :=
  (word c t ct).map GateStream.rawStep

@[simp] theorem decode_raw {q : ℕ} (c t : Fin q) (ct : c ≠ t) :
    (raw c t ct).mapM (decodeStep q) = some (word c t ct) := by
  unfold raw
  generalize word c t ct = ops
  induction ops with
  | nil => rfl
  | cons g tail ih => simp only [List.map_cons,List.mapM_cons,GateStream.decodeStep_rawStep,ih]; rfl

noncomputable section
open scoped Classical

private abbrev Spectators {q : ℕ} (t : Fin q) := {i : Fin q // i ≠ t} → Bool

private def restrictWire {q : ℕ} (t : Fin q) (a : Bits q) : Spectators t := fun i => a i.val

private def blocks {q : ℕ} (t : Fin q) (B : Spectators t → Matrix Bool Bool ℂ) : Operator (2^q) :=
  (Matrix.blockDiagonal B).submatrix (splitWire t) (splitWire t)

private theorem blocks_mul {q : ℕ} (t : Fin q) (B C : Spectators t → Matrix Bool Bool ℂ) :
    blocks t B * blocks t C = blocks t (fun s => B s * C s) := by
  rw [blocks,blocks,blocks,Matrix.submatrix_mul_equiv,Matrix.blockDiagonal_mul]

private theorem blocks_adjoint {q : ℕ} (t : Fin q) (B : Spectators t → Matrix Bool Bool ℂ) :
    (blocks t B)ᴴ = blocks t (fun s => (B s)ᴴ) := by
  rw [blocks,blocks,Matrix.conjTranspose_submatrix,Matrix.blockDiagonal_conjTranspose]

private theorem blocks_entry {q : ℕ} (t : Fin q) (B : Spectators t → Matrix Bool Bool ℂ) (a b : Bits q) :
    blocks t B (basis q a) (basis q b) =
      if restrictWire t a = restrictWire t b then B (restrictWire t b) (a t) (b t) else 0 := by
  simp only [blocks,Matrix.submatrix_apply,Matrix.blockDiagonal_apply,splitWire,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.funSplitAt]
  split <;> split
  · rename_i same _
    exact congrArg (fun s : Spectators t => B s (a t) (b t)) same
  · rename_i same bad
    exact (bad same).elim
  · rename_i bad same
    exact (bad same).elim
  · rfl

private def D (z : ℂ) : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b then z else 1

private def X : Matrix Bool Bool ℂ := fun a b => if a = !b then 1 else 0

private theorem d_mul (z w : ℂ) : D z * D w = D (z*w) := by
  rw [D,D,D,Matrix.diagonal_mul_diagonal]
  congr 1
  funext b
  cases b <;> simp

private theorem d_adj (z : ℂ) : (D z)ᴴ = D (star z) := by
  rw [D,D,Matrix.diagonal_conjTranspose]
  congr 1
  funext b
  cases b <;> simp

@[simp] private theorem d_one : D 1 = 1 := by simp [D]

private theorem phase_blocks {q : ℕ} (t : Fin q) :
    step (stepOf (.t t)) = blocks t (fun _ => D (angle 1)) := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (basis q).surjective i
  obtain ⟨b,rfl⟩ := (basis q).surjective j
  rw [step_forward,Local.denote,t_entry,blocks_entry]
  by_cases h : restrictWire t a = restrictWire t b
  · have same : a = b ↔ a t = b t := by
      refine ⟨fun e => congrFun e _,fun here => ?_⟩
      funext i
      by_cases atTarget : i = t
      · simpa [atTarget] using here
      · exact congrFun h ⟨i,atTarget⟩
    by_cases here : a t = b t <;> simp [h,same,here,tFactor,D]
  · have ne : a ≠ b := fun eq => h (by rw [eq])
    simp [h,ne]

private theorem hadamard_blocks {q : ℕ} (t : Fin q) :
    step (stepOf (.h t)) = blocks t (fun _ => hMatrix) := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (basis q).surjective i
  obtain ⟨b,rfl⟩ := (basis q).surjective j
  simp [step_forward,Local.denote,h_entry,blocks_entry,restrictWire,funext_iff,Subtype.forall]

private theorem cnot_blocks {q : ℕ} (c t : Fin q) (ct : c ≠ t) :
    step (stepOf (.cnot c t ct)) = blocks t (fun s => if s ⟨c,ct⟩ then X else 1) := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (basis q).surjective i
  obtain ⟨b,rfl⟩ := (basis q).surjective j
  rw [step_forward,cnot_entry,blocks_entry]
  have same : a = Function.update b t (xor (b t) (b c)) ↔
      restrictWire t a = restrictWire t b ∧ a t = xor (b t) (b c) := by
    constructor
    · intro e
      subst a
      exact ⟨funext fun i => Function.update_of_ne i.property _ _,Function.update_self _ _ _⟩
    · intro ⟨off,on⟩
      funext i
      by_cases hit : i = t
      · subst i
        simpa using on
      · rw [Function.update_of_ne hit]
        exact congrFun off ⟨i,hit⟩
  simp only [same]
  cases enabled : b c <;>
    by_cases off : restrictWire t a = restrictWire t b <;>
    simp [enabled,off,restrictWire,X,Matrix.one_apply]

open private OwfCommit.FiniteGateSet.hMatrix_adjoint OwfCommit.FiniteGateSet.hMatrix_unitary
  OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet

private theorem h_sq : hMatrix * hMatrix = 1 := by
  simpa only [OwfCommit.FiniteGateSet.hMatrix_adjoint] using
    OwfCommit.FiniteGateSet.hMatrix_unitary

private theorem h_x_h : hMatrix * X * hMatrix = D (-1) := by
  ext a b : 1
  cases a <;> cases b <;>
    norm_num [Matrix.mul_apply,Fintype.sum_bool,D,X,hMatrix,Matrix.diagonal_apply,
      OwfCommit.FiniteGateSet.scale_square]

private def R : Matrix Bool Bool ℂ := D Complex.I * hMatrix * D (angle 1) * hMatrix * D (-Complex.I)

private theorem r_adj : Rᴴ = D Complex.I * hMatrix * D (star (angle 1)) * hMatrix * D (-Complex.I) := by
  simp [R,Matrix.conjTranspose_mul,d_adj,OwfCommit.FiniteGateSet.hMatrix_adjoint,
    Matrix.mul_assoc]

private theorem r_unit : R * Rᴴ = 1 := by
  rw [r_adj,R]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D (-Complex.I)),d_mul]
  simp only [neg_mul,Complex.I_mul_I,neg_neg,d_one,Matrix.one_mul]
  rw [← Matrix.mul_assoc hMatrix hMatrix,h_sq,Matrix.one_mul,
    ← Matrix.mul_assoc (D (angle 1)),d_mul,angle_unit,d_one,Matrix.one_mul,
    ← Matrix.mul_assoc hMatrix hMatrix,h_sq,Matrix.one_mul,d_mul]
  simp

private theorem angle_exact : angle 1 = invSqrtTwo + invSqrtTwo * Complex.I := by
  have half : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)]
    rw [pow_two,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have arg : ((Real.pi : ℂ) / (2 : ℂ) ^ (1+1)) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; norm_num
  rw [angle,mul_comm Complex.I,arg,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_four,Real.sin_pi_div_four,half]
  rfl

private theorem angle_conj : star (angle 1) = invSqrtTwo - invSqrtTwo * Complex.I := by
  rw [angle_exact]
  simp [invSqrtTwo,sub_eq_add_neg,mul_neg]

private theorem r_z_r : R * D (-1) * Rᴴ = hMatrix := by
  rw [r_adj,R]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D (-Complex.I)) (D (-1)),d_mul,
    ← Matrix.mul_assoc (D (-Complex.I * -1)),d_mul]
  have cent : D (-Complex.I * -1 * Complex.I) = D (-1) := by simp [Complex.I_mul_I]
  rw [cent,← Matrix.mul_assoc hMatrix (D (-1))]
  have hz : hMatrix * D (-1) * hMatrix = X := by
    rw [← h_x_h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc hMatrix hMatrix,h_sq,Matrix.one_mul,Matrix.mul_one]
  rw [← Matrix.mul_assoc (hMatrix * D (-1)) hMatrix,hz]
  let Z : Matrix Bool Bool ℂ := Matrix.of fun a b =>
    if a = b then 0 else if a then angle 1 else star (angle 1)
  have inner : D (angle 1) * X * D (star (angle 1)) = Z := by
    ext a b : 1
    unfold D
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    cases a <;> cases b <;> simp [X,Z]
  rw [← Matrix.mul_assoc (D (angle 1)) X,← Matrix.mul_assoc (D (angle 1) * X),inner,
    ← Matrix.mul_assoc hMatrix _ (hMatrix * D (-Complex.I)),← Matrix.mul_assoc _ hMatrix (D (-Complex.I))]
  let total := (angle 1 + star (angle 1)) / 2
  let diff := (angle 1 - star (angle 1)) / 2
  have mixed : hMatrix * Z * hMatrix = Matrix.of (fun a b =>
      if a then if b then -total else -diff else if b then diff else total) := by
    ext a b : 1
    have half := OwfCommit.FiniteGateSet.scale_square
    cases a <;> cases b <;>
      simp [Matrix.mul_apply,hMatrix,Z,total,diff]
    · linear_combination (angle 1 + (starRingEnd ℂ) (angle 1)) * half
    · linear_combination (angle 1 - (starRingEnd ℂ) (angle 1)) * half
    · linear_combination ((starRingEnd ℂ) (angle 1) - angle 1) * half
    · linear_combination -(angle 1 + (starRingEnd ℂ) (angle 1)) * half
  rw [mixed]
  ext a b : 1
  unfold D
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  have tval : total = invSqrtTwo := by dsimp only [total]; rw [angle_conj,angle_exact]; ring
  have dval : diff = invSqrtTwo * Complex.I := by dsimp only [diff]; rw [angle_conj,angle_exact]; ring
  have i2 : Complex.I ^ 2 = -1 := by rw [pow_two,Complex.I_mul_I]
  cases a <;> cases b <;>
    simp [hMatrix,tval,dval] <;> ring_nf <;> simp [i2]

private theorem rotation_blocks {q : ℕ} (t : Fin q) :
    run (rotate t false) = blocks t (fun _ => R) := by
  simp only [rotate,run,Matrix.one_mul,phase_blocks,hadamard_blocks,step_inverse]
  rw [show (Local.t t).denote.val = blocks t (fun _ => D (angle 1)) from phase_blocks t]
  simp only [blocks_adjoint,d_adj,blocks_mul,d_mul,angle_square,angle_zero,R]
  congr 1
  funext s
  have sq : star (angle 1) * star (angle 1) = -Complex.I := by
    change (starRingEnd ℂ) (angle 1) * (starRingEnd ℂ) (angle 1) = _
    rw [← map_mul (starRingEnd ℂ),angle_square,angle_zero]
    simp
  rw [Matrix.mul_assoc _ (D (star (angle 1))),d_mul,sq]

/-- On the entire physical register, this word applies H to the target
exactly in the sector where the control is one. -/
theorem entry {q : ℕ} (c t : Fin q) (ct : c ≠ t) (a b : Bits q) :
    run (word c t ct) (basis q a) (basis q b) =
      if ∀ i : Fin q, i ≠ t → a i = b i then
        if b c then hMatrix (a t) (b t) else (1 : Matrix Bool Bool ℂ) (a t) (b t)
      else 0 := by
  have exactBlock : run (word c t ct) = blocks t (fun s => if s ⟨c,ct⟩ then hMatrix else 1) := by
    have undo : rotate t true = backward (rotate t false) := rfl
    simp only [word,undo,run_append,run_backward,rotation_blocks,run,Matrix.one_mul,hadamard_blocks,
      cnot_blocks,blocks_adjoint,blocks_mul]
    congr 1
    funext s
    cases s ⟨c,ct⟩
    · simp [h_sq,r_unit]
    · simp only [ite_true,h_x_h]
      exact (Matrix.mul_assoc _ _ _).symm.trans r_z_r
  rw [exactBlock,blocks_entry]
  cases h : b c <;> simp [restrictWire,h,funext_iff,Subtype.forall]

end
end OwfCommit.OpeningControlledGateHadamard
