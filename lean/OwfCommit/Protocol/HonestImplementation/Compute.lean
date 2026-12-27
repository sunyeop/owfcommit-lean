import OwfCommit.Protocol.HonestImplementation.Calendar
import OwfCommit.Protocol.HonestImplementation.Maximum
import OwfCommit.Machines.WordAlgorithms.Sum

/-! Evaluate the regular tree by a weighted sum of level charges, and compute the exact sender width. -/
namespace OwfCommit.HonestImplementationCompute

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open ThresholdParameters HonestImplementationLevels HonestImplementationSeeds
open HonestImplementationMaximum (usage maxSender)
open HonestImplementationCalendar (rowBits exchange coins charge line phase)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n h a d j b : X → ℕ} {u : X → Word}

theorem calcK (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => k (n x)) :=
  maximum input (number input 1680) (logTwo input N)

theorem out (input : Fits r u) (N : Computes r u (digits n)) (J : Computes r u (digits j)) :
    Computes r u (digits fun x => output (n x) (j x)) :=
  plus input (calcK input N) (times input (number input 37) (minus input (logTwo input N) J))

theorem bound7 (input : Fits r u) (N : Computes r u (digits n)) :
    Poly r (fun x => 7^depth (n x)) := by
  apply (((const r 2).mul ((size input N).add (const r 1))).pow 3).mono
  intro x
  calc
    _ ≤ 8^depth (n x) := Nat.pow_le_pow_left (by decide) _
    _ = (2^depth (n x))^3 := by rw [← pow_mul,Nat.mul_comm, pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_left (ExchangeCost.depth_power_bound _) _

theorem perLevel (input : Fits r u) (H : Computes r u (digits h)) (budget : Poly r (fun x => 7^h x))
    (f : X → ℕ → ℕ)
    (body : Computes (source (fun x => h x+1) r) (extended (fun x => h x+1) u)
      (digits fun i => f i.1 i.2.val)) :
    Computes r u (digits fun x => levels (f x) (h x)) := by
  have L := plus input H (number input 1)
  have p := room input L
  have exp := minus p (lift input L H) (GateArithmeticTable.index input L)
  have bound := budget.restrict (fun i : Range (fun x => h x+1) => i.1)
  have mul := septenary p exp (bound.mono fun i =>
    Nat.pow_le_pow_right (by decide : 0 < 7) (Nat.sub_le _ _))
  exact WordAlgorithmSum.sum input L
    (f := fun x i => 7^(h x-i.val)*f x i.val) (times p mul body)

theorem leaf (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d)) :
    Computes r u (digits fun x => sourceCost (n x) (d x)) := by
  have two := number input 2
  have threshold := plus input (times input two (logTwo input N)) (number input 4)
  exact minus input (times input (number input 14) (maximum input N D))
    (minus input N (times input two threshold))

theorem middle (input : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => middleCost (a x)) :=
  minus input (times input (number input 14) (times input (number input 7) A))
    (minus input (times input (number input 8) (minus input A (number input 1))) (number input 6))

theorem top (input : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => topCost (a x)) :=
  minus input (times input (number input 14) A)
    (plus input A (times input (number input 2) (WordAlgorithmSum.floor input A (number input 42))))

theorem sourceOrMiddle (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d))
    (J : Computes r u (digits j)) :
    Computes r u (digits fun x => usage (n x) (d x) (j x)) := by
  have A := plus input N (leaf input N D)
  have B := middle input (out input N (minus input J (number input 1)))
  apply numEq (testLt input J (number input 1) A B)
  intro x
  simp [usage]

theorem sender (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d))
    (A : Computes r u (digits a)) :
    Computes r u (digits fun x => maxSender (n x) (d x) (a x)) := by
  have H := logTwo input N
  have L := plus input H (number input 1)
  have nodes := perLevel input H (bound7 input N) (fun x => usage (n x) (d x))
    (sourceOrMiddle (room input L) (lift input L N) (lift input L D) (GateArithmeticTable.index input L))
  have root := top input (times input A (calcK input N))
  exact plus input (plus input (times input A nodes) root) (plus input A A)

end OwfCommit.HonestImplementationCompute
