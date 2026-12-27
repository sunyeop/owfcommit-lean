import OwfCommit.Hashing.TargetReduction.Mean
import OwfCommit.Hashing.InteractiveHashing

/-! Independent binary matrix rows. Changing one column gives the exact conditional
key sampler and the joint collision probability for three distinct words. -/
namespace OwfCommit.TargetReductionLinear

open TargetReductionMean InteractiveHashing
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {v r : ℕ}

abbrev MatrixKey (v r : ℕ) := Fin r → Bits v

def plus (x y : Bits r) : Bits r := fun i => (x i).xor (y i)
def trans (u : Bits r) : Bits r ≃ Bits r where
  toFun x := plus x u
  invFun x := plus x u
  left_inv x := by funext i; simp [plus]
  right_inv x := by funext i; simp [plus]

def linear (M : MatrixKey v r) (x : Bits v) : Bits r := fun j => innerProduct (M j) x

def diff (M : MatrixKey v r) (x y : Bits v) : Bits r := plus (linear M x) (linear M y)

def flip (i : Fin v) (b : Bool) (x : Bits v) : Bits v :=
  fun j => if j = i then (x j).xor b else x j

def move (i : Fin v) (t : Bits r) : MatrixKey v r ≃ MatrixKey v r where
  toFun M := fun j => flip i (t j) (M j)
  invFun M := fun j => flip i (t j) (M j)
  left_inv M := by funext j k; by_cases h : k=i <;> simp [flip,h]
  right_inv M := by funext j k; by_cases h : k=i <;> simp [flip,h]

theorem flip_eval (i : Fin v) (b : Bool) (x s : Bits v) :
    innerProduct (flip i b s) x = (innerProduct s x).xor (b && x i) := by
  induction v with
  | zero => exact Fin.elim0 i
  | succ v ih =>
    cases i using Fin.cases with
    | zero =>
      have tail : Fin.tail (flip 0 b s) = Fin.tail s := by
        funext j; simp [Fin.tail,flip]
      rw [innerProduct,innerProduct,tail]
      have head : flip 0 b s 0 = (s 0).xor b := by simp [flip]
      rw [head]
      exact (by decide : ∀ a b c d : Bool, ((a.xor b) && c).xor d =
        ((a && c).xor d).xor (b && c)) _ _ _ _
    | succ k =>
      have tail : Fin.tail (flip k.succ b s) = flip k b (Fin.tail s) := by
        funext j; simp [Fin.tail,flip]
      have head : flip k.succ b s 0 = s 0 := by simp [flip,Ne.symm (Fin.succ_ne_zero k)]
      rw [innerProduct,innerProduct,tail,head,ih]
      exact (by decide : ∀ a b c : Bool, a.xor (b.xor c) = (a.xor b).xor c) _ _ _

theorem diff_move (i : Fin v) (t : Bits r) (M : MatrixKey v r) (x y : Bits v) :
    diff (move i t M) x y = if x i = y i then diff M x y else plus (diff M x y) t := by
  funext j
  simp only [diff,linear,plus,move,Equiv.coe_fn_mk,flip_eval,ite_apply]
  cases x i <;> cases y i <;> cases t j <;>
    cases innerProduct (M j) x <;> cases innerProduct (M j) y <;> rfl

theorem eq_move (i : Fin v) (t : Bits r) (M : MatrixKey v r) {x y : Bits v} (d : x i ≠ y i) :
    linear (move i t M) x = linear (move i t M) y ↔ t = diff M x y := by
  have e : ∀ u z : Bits r, u = z ↔ plus u z = fun _ => false := by
    intro u z
    simp only [funext_iff,plus]
    exact forall_congr' fun j => (by decide : ∀ a b : Bool, a=b ↔ a.xor b = false) _ _
  rw [e,eq_comm (a := t),e (diff M x y)]
  change diff (move i t M) x y = _ ↔ _
  rw [diff_move,ite_eq_right d]

theorem avg_move (i : Fin v) (f : MatrixKey v r → ℝ) :
    avg f = avg (fun M => avg fun t => f (move i t M)) := by
  rw [avg_comm]
  simp only [avg_equiv,avg_const]

def force (i : Fin v) (x y : Bits v) (M : MatrixKey v r) : MatrixKey v r :=
  move i (diff M x y) M

def rate (r : ℕ) : ℝ := 1 / 2^r

theorem rate_pos (r : ℕ) : 0 < rate r := by unfold rate; positivity

theorem condition {x y : Bits v} (i : Fin v) (d : x i ≠ y i) (f : MatrixKey v r → ℝ) :
    avg (fun M => mark (linear M x = linear M y) * f M) =
      rate r * avg (fun M => f (force i x y M)) := by
  rw [avg_move i,← avg_scale]
  apply avg_congr
  intro M
  simp only [eq_move i _ _ d]
  rw [avg_single]
  simp [force,rate,div_eq_mul_inv,mul_comm]

theorem collision {x y : Bits v} (d : x ≠ y) (r : ℕ) :
    avg (fun M : MatrixKey v r => mark (linear M x = linear M y)) = rate r := by
  obtain ⟨i,di⟩ := Function.ne_iff.mp d
  simpa using condition i di (fun _ : MatrixKey v r => (1 : ℝ))

private theorem joint_fixed {x y z : Bits v} (i : Fin v) (d : x i ≠ y i)
    (eq : x i = z i) (ne : x ≠ z) (r : ℕ) :
    avg (fun M : MatrixKey v r => mark (linear M x = linear M y) *
      mark (linear M x = linear M z)) = rate r * rate r := by
  rw [condition i d,← collision ne]
  congr 1
  apply avg_congr
  intro M
  apply mark_congr
  have e : ∀ u z : Bits r, u = z ↔ plus u z = fun _ => false := by
    intro u z
    simp only [funext_iff,plus]
    exact forall_congr' fun j => (by decide : ∀ a b : Bool, a=b ↔ a.xor b = false) _ _
  rw [e,e (linear M x)]
  change diff (move i _ M) x z = _ ↔ diff M x z = _
  rw [diff_move,ite_eq_left eq]

theorem joint {x y z : Bits v} (d : x ≠ y) (a : x ≠ z) (b : y ≠ z) (r : ℕ) :
    avg (fun M : MatrixKey v r => mark (linear M x = linear M y) *
      mark (linear M x = linear M z)) = rate r * rate r := by
  obtain ⟨i,di⟩ := Function.ne_iff.mp d
  by_cases h : x i = z i
  · exact joint_fixed i di h a r
  · have yz : y i = z i :=
      (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ di h
    rw [← joint_fixed i (Ne.symm di) yz b r]
    apply avg_congr
    intro M
    rw [← mark_mul,← mark_mul]
    apply mark_congr
    exact ⟨fun ⟨p,q⟩ => ⟨p.symm,p.symm.trans q⟩,fun ⟨p,q⟩ => ⟨p.symm,p.symm.trans q⟩⟩

theorem deltaLaw {x y : Bits v} (d : x ≠ y) (f : Bits r → ℝ) :
    avg (fun M : MatrixKey v r => f (diff M x y)) = avg f := by
  obtain ⟨i,di⟩ := Function.ne_iff.mp d
  rw [avg_move i]
  simp only [diff_move,ite_eq_right di]
  refine (avg_congr (g := fun _ => avg f) ?_).trans (avg_const _)
  intro M
  rw [← avg_equiv (trans (diff M x y)) f]
  apply avg_congr
  intro t
  congr 1
  funext j
  simp [trans,plus,Bool.xor_comm]

def affine (k : MatrixKey v r × Bits r) (x : Bits v) : Bits r := plus k.2 (linear k.1 x)

theorem affineLaw (x : Bits v) (f : Bits r → ℝ) :
    avg (fun k : MatrixKey v r × Bits r => f (affine k x)) = avg f := by
  rw [avg_pair]
  refine (avg_congr (g := fun _ => avg f) ?_).trans (avg_const _)
  exact fun M => avg_equiv (trans (linear M x)) f

theorem pairLaw {x y : Bits v} (d : x ≠ y) (f : Bits r → Bits r → ℝ) :
    avg (fun k : MatrixKey v r × Bits r => f (affine k x) (affine k y)) =
      avg (fun u => avg (f u)) := by
  rw [avg_pair]
  calc
    _ = avg (fun M : MatrixKey v r => avg fun u => f u (plus u (diff M x y))) := by
      apply avg_congr
      intro M
      rw [← avg_equiv (trans (linear M x)) (fun z => f (affine (M,z) x) (affine (M,z) y))]
      apply avg_congr
      intro u
      apply congrArg₂ f
      · funext j; simp [affine,trans,plus]
      · funext j
        simp only [affine,trans,plus,diff,Equiv.coe_fn_mk,Bool.xor_assoc]
    _ = _ := by
      rw [avg_comm]
      apply avg_congr
      intro u
      rw [deltaLaw d (fun t => f u (plus u t))]
      rw [← avg_equiv (trans u) (f u)]
      apply avg_congr
      intro t
      congr 1
      funext j
      simp [trans,plus,Bool.xor_comm]

end
end OwfCommit.TargetReductionLinear
