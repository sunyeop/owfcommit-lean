import V19HonestProofSeeds

/-! Compute the maximum sender width without enumerating the threshold grid. -/
namespace OwfCommit.V19HonestProofMaximum

open NativeHonestTree NativeTape NativeTape.Reader NativeTreeProtocol V19Parameters
open HonestOpening TwoPhaseCommitment
open V19HonestProofLevels
open V19HonestProofSeeds
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

def usage (n d j : ℕ) :=
  if j = 0 then n+sourceCost n d else middleCost (output n (j-1))

def maxSender (n d N : ℕ) :=
  N * levels (usage n d) (depth n) + topCost (N*k n) + (N+N)

variable {n N : ℕ} (d : ℕ) (h : output n 0 < n) (θ : Grid n (N+1))

theorem formula :
    V19Grid.senderWidthAt d N h θ =
      (N+1)*levels (value seeds n (widths d θ h)) (depth n) +
      topCost ((N+1)*k n) + ((N+1)+(N+1)) := by
  change (Reader.tree (pad (m := n) (inputWidth n d)) (V19Parameters.tree d θ h (Nat.zero_lt_succ _))).width +
    ((N+1)+(N+1)) = _
  rw [tape,V19Parameters.tree,total,top_equal]

theorem at_parent (j : ℕ) :
    value seeds n (widths d θ h) (j+1) = usage n d (j+1) := by
  simp only [value,Nat.succ_ne_zero,ite_false,Nat.zero_add,usage,Nat.add_sub_cancel,widths]
  exact internal_equal n j _

theorem upper : V19Grid.senderWidthAt d N h θ ≤ maxSender n d (N+1) := by
  rw [formula,maxSender]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  unfold levels
  apply Finset.sum_le_sum
  intro i _
  apply Nat.mul_le_mul_left
  cases e : i.val with
  | zero => exact Nat.add_le_add_left (source_le d _ θ.1.isLt h) n
  | succ j => exact (at_parent d h θ j).le

theorem optimal (chosen : θ.1.val+1 = cut n) :
    V19Grid.senderWidthAt d N h θ = maxSender n d (N+1) := by
  have e : value seeds n (widths d θ h) = usage n d := by
    funext j
    cases j with
    | zero => exact congrArg (n+·) (source_eq d _ θ.1.isLt h chosen)
    | succ j => exact at_parent d h θ j
  rw [formula,e,maxSender]

theorem maximum (N : ℕ) : V19Grid.senderMax d N h = maxSender n d (N+1) := by
  obtain ⟨p,q⟩ := cut_valid h
  let u : Grid n (N+1) := (⟨cut n-1,by omega⟩,fun _ => 0,0)
  apply le_antisymm
  · exact Finset.sup_le fun i _ => upper d h i
  · rw [← optimal d h u (Nat.sub_add_cancel p)]
    exact V19Grid.senderWidth_le d N h u

end

end OwfCommit.V19HonestProofMaximum
