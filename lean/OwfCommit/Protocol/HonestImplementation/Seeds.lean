import OwfCommit.Protocol.HonestImplementation.Levels

/-! The sum of both internal seed lengths is independent of the threshold. At a source, one public threshold maximizes it. -/
namespace OwfCommit.HonestImplementationSeeds

open NativeHonestTree NativeTape NativeTape.Reader NativeTreeProtocol ThresholdParameters
open HonestOpening TwoPhaseCommitment
open HonestImplementationLevels
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def cut (n : ℕ) := 2*depth n+4

def sourceCost (n d : ℕ) := 14*inputWidth n d - (n-2*cut n)

def middleCost (v : ℕ) := 14*(7*v) - (8*(v-1)-6)

def topCost (w : ℕ) := 14*w - (w+2*(w/42))

theorem add_seeds (p q : NodeSpec) (v : ℕ) (hp : p.inputWidth = v) (hq : q.inputWidth = v) :
    seeds p q = 14*v - (p.hashWidth+q.hashWidth) := by
  have a := p.hashFit
  have b := q.hashFit
  unfold seeds NodeSpec.seedWidth
  omega

theorem internal_equal (n j : ℕ) (i : Fin 7) :
    seeds (internal n j i false) (internal n j i true) = middleCost (output n j) := by
  rw [add_seeds _ _ (7*output n j) rfl rfl]
  change _ - (branchWidth i (output n j) false + branchWidth i (output n j) true) = _
  let w := output n j-1
  have hi : 3 ≤ w := by
    have p := k_min n
    unfold w output
    omega
  have sum : (i.val+1)*w+(7-i.val)*w = 8*w := by
    rw [← Nat.add_mul,show i.val+1+(7-i.val) = 8 by omega]
  have left : w ≤ (i.val+1)*w := Nat.le_mul_of_pos_left _ (by omega)
  have right : w ≤ (7-i.val)*w := Nat.le_mul_of_pos_left _ (by omega)
  change 14*(7*output n j)-((i.val+1)*w-3+((7-i.val)*w-3)) = 14*(7*output n j)-(8*w-6)
  omega

theorem split_root (N k β : ℕ) (b : Bool) :
    rootHash N k β b = (if b then N-β else β)*k + N*k/42 := by
  unfold rootHash
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem top_equal (n N : ℕ) (i : Fin (N+1)) (h : 0 < N) :
    seeds (rootSpec n N i h false) (rootSpec n N i h true) = topCost (N*k n) := by
  rw [add_seeds _ _ (N*k n) rfl rfl]
  change 14*(N*k n)-(rootHash N (k n) i.val false + rootHash N (k n) i.val true) = _
  rw [split_root,split_root]
  have sum : i.val*k n+(N-i.val)*k n = N*k n := by
    rw [← Nat.add_mul,show i.val+(N-i.val) = N by omega]
  simp only [Bool.false_eq_true,ite_false,ite_true,topCost]
  omega

theorem cut_valid {n : ℕ} (h : output n 0 < n) : 0 < cut n ∧ 2*cut n ≤ n := by
  have p := k_min n
  unfold output at h
  unfold cut
  omega

theorem source_le {n : ℕ} (d t : ℕ) (ht : t ≤ n) (h : output n 0 < n) :
    seeds (sourceSpec d t ht h false) (sourceSpec d t ht h true) ≤ sourceCost n d := by
  rw [add_seeds _ _ (inputWidth n d) rfl rfl]
  change 14*inputWidth n d - ((t-cut n)+(n-t-cut n)) ≤ _
  unfold sourceCost
  omega

theorem source_eq {n : ℕ} (d t : ℕ) (ht : t ≤ n) (h : output n 0 < n) (chosen : t = cut n) :
    seeds (sourceSpec d t ht h false) (sourceSpec d t ht h true) = sourceCost n d := by
  rw [add_seeds _ _ (inputWidth n d) rfl rfl]
  change 14*inputWidth n d - ((t-cut n)+(n-t-cut n)) = _
  unfold sourceCost
  omega

end OwfCommit.HonestImplementationSeeds
