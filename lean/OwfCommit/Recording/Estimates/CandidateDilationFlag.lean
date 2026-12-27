import OwfCommit.Recording.Estimates.CandidateDilation

/-! Reversible finite candidate-label writing. The environment is an input
to the label function and is left unchanged by the permutation. -/
namespace OwfCommit.CandidateDilationFlag

open Matrix TwoPhaseCommitment
open CandidateDilation FiniteGateSet SZKPhaseColumns
open scoped Classical
noncomputable section
set_option quotPrecheck false

private theorem split_append {a e : ℕ} (front : Bits a) (env : Bits e) :
    splitTape a e (Fin.append front env) = (front,env) := by
  apply Prod.ext <;> funext i
  · exact Fin.append_left front env i
  · exact Fin.append_right front env i

/-- Invalid environment indices carry the abort flag and the all-zero candidate. -/
def label {n e w : ℕ} (read : Fin w → Option (Bits n)) (env : Bits e) : Option (Bits n) :=
  let j := basis e env
  if h : j.val < w then read ⟨j.val,h⟩ else none

def mask {n e w : ℕ} (read : Fin w → Option (Bits n)) (env : Bits e) : Bits (n+1) :=
  Fin.cons (label read env).isSome ((label read env).getD (fun _ => false))

private def writePair {n e w : ℕ} (read : Fin w → Option (Bits n)) (p : Bits (n+1) × Bits e) :
    Bits (n+1) × Bits e :=
  (fun i => xor (p.1 i) (mask read p.2 i), p.2)

private theorem writePair_involutive {n e w : ℕ} (read : Fin w → Option (Bits n)) :
    Function.Involutive (writePair (e := e) read) := by
  intro p
  apply Prod.ext
  · funext i
    change xor (xor (p.1 i) (mask read p.2 i)) (mask read p.2 i) = p.1 i
    cases p.1 i <;> cases mask read p.2 i <;> rfl
  · rfl

/-- The same lookup can be uncomputed by XORing the same prefix again. -/
def writer {n e w : ℕ} (read : Fin w → Option (Bits n)) : Equiv.Perm (Bits (n+1+e)) :=
  (splitTape (n+1) e).symm.permCongr ((writePair_involutive (e := e) read).toPerm)

theorem writer_split {n e w : ℕ} (read : Fin w → Option (Bits n)) (x : Bits (n+1+e)) :
    splitTape (n+1) e (writer read x) =
      (fun i => xor ((splitTape (n+1) e x).1 i) (mask read (splitTape (n+1) e x).2 i),
        (splitTape (n+1) e x).2) := by
  simp [writer, Equiv.permCongr_apply, Function.Involutive.toPerm, writePair]

theorem writer_environment {n e w : ℕ} (read : Fin w → Option (Bits n)) (x : Bits (n+1+e)) :
    (splitTape (n+1) e (writer read x)).2 = (splitTape (n+1) e x).2 := by
  rw [writer_split]

theorem writer_involutive {n e w : ℕ} (read : Fin w → Option (Bits n)) :
    Function.Involutive (writer (e := e) read) := by
  intro x
  apply (splitTape (n+1) e).injective
  rw [writer_split, writer_split]
  exact writePair_involutive read (splitTape (n+1) e x)

/-- Embed the old basis index in the environment before writing the candidate. -/
def blankPlacement {n e w : ℕ} (h : w ≤ 2^e) : Fin w ↪ Fin (2^(n+1+e)) where
  toFun j := basis _ (Fin.append (fun _ : Fin (n+1) => false) ((basis e).symm (Fin.castLE h j)))
  inj' := by
    intro i j eq
    have env := congrArg (fun x => (splitTape (n+1) e x).2) ((basis _).injective eq)
    rw [split_append, split_append] at env
    exact Fin.ext (congrArg (fun k : Fin (2^e) => k.val) ((basis e).symm.injective env))

def basisWriter {n e w : ℕ} (read : Fin w → Option (Bits n)) : Equiv.Perm (Fin (2^(n+1+e))) :=
  (basis (n+1+e)).permCongr (writer read)

@[simp] theorem writer_placement {n e w : ℕ} (h : w ≤ 2^e) (read : Fin w → Option (Bits n))
    (j : Fin w) : basisWriter (e := e) read (blankPlacement (n := n) h j) = placement h read j := by
  let env := (basis e).symm (Fin.castLE h j)
  change ((basis (n+1+e)).permCongr (writer read))
    (basis _ (Fin.append (fun _ : Fin (n+1) => false) env)) =
    basis _ (Fin.append (Fin.cons (read j).isSome ((read j).getD (fun _ => false))) env)
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  apply congrArg (fun x : Bits (n+1+e) => basis (n+1+e) x)
  apply (splitTape (n+1) e).injective
  rw [writer_split, split_append, split_append]
  have hl : label read env = read j := by
    unfold label env
    rw [Equiv.apply_symm_apply, dite_eq_left (show (Fin.castLE h j).val < w from j.isLt)]
    rfl
  simp [mask, hl]

/-- A finite permutation unitary for the reversible lookup. This definition
does not supply a uniform local-gate implementation of the lookup table. -/
def gate {n e w : ℕ} (read : Fin w → Option (Bits n)) : unitaryGroup (Fin (2^(n+1+e))) ℂ :=
  columnUnitary (basisWriter read) (fun _ => 1) (fun _ => by simp)

/-- Applying the actual label-writing permutation to the blank prefix yields
the coherent placement used in the candidate dilation. -/
theorem gate_injection {n e w : ℕ} (h : w ≤ 2^e) (read : Fin w → Option (Bits n)) :
    (gate (e := e) read).val * SZKForwardLift.injection (blankPlacement (n := n) h) =
      SZKForwardLift.injection (placement h read) := by
  ext i j : 1
  rw [Matrix.mul_apply]
  change (∑ k : Fin (2^(n+1+e)), (if i = basisWriter (e := e) read k then (1 : ℂ) else 0) *
    (if k = blankPlacement (n := n) h j then (1 : ℂ) else 0)) = if i = placement h read j then 1 else 0
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, writer_placement]

end
end OwfCommit.CandidateDilationFlag
