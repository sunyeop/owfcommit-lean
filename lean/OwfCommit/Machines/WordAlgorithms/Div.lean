import OwfCommit.Machines.WordAlgorithms.Descent
import OwfCommit.OneWayness.FairTapeMachine

/-! Exact unary ceiling division, including denominator zero, and ceiling logarithm. -/
namespace OwfCommit.WordAlgorithmDiv

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
open WordAlgorithmCalc WordAlgorithmMove StackProgramCompose
open WordAlgorithmSave WordAlgorithmFlush StackProgramEmbed
open WordAlgorithmInvoke
open WordAlgorithmJoin
open WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair StackProgramSplit
open WordAlgorithmCompare
open WordAlgorithmDescent
open FairTapeMachine (WidthProgram)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def bit (m : ℕ) : ℕ := if 0 < m then 1 else 0

def divideRule : Rule where
  value a b := (WidthProgram.ceiling a b).1
  next a b := a-b
  tick a b := bit a * bit b
  invariant a b := by
    conv_rhs => rw [WidthProgram.ceiling]
    by_cases x : 0 < a
    · by_cases y : 0 < b
      · simp [bit,x,y,Nat.add_comm]
      · have z : b = 0 := by omega
        subst b
        rw [Nat.sub_zero]
        simp [bit]
    · have z : a = 0 := by omega
      subst a
      simp [bit]
  bound a b := by unfold bit; split_ifs <;> decide
  drops a b h := by
    rw [WidthProgram.ceiling] at h
    split at h
    · omega
    · exact False.elim (Nat.lt_irrefl 0 h)
  shrinks a b := Nat.sub_le ..

theorem divide_exact : Implemented divideRule where
  step p a b := minus p a b
  count p a b := times p (positive p a) (positive p b)

def logRule : Rule where
  value a _ := (WidthProgram.log a).1
  next a _ := (a+1)/2
  tick a _ := bit (a-1)
  invariant a _ := by
    by_cases h : 2 ≤ a
    · conv_rhs => rw [WidthProgram.log,dite_eq_left h]
      have e : 0 < a-1 := by omega
      simp [bit,e,Nat.add_comm]
    · have e : (a+1)/2 = a := by omega
      have z : ¬ 0 < a-1 := by omega
      rw [e,bit,ite_eq_right z,Nat.zero_add]
  bound a _ := by unfold bit; split <;> decide
  drops a _ h := by
    rw [WidthProgram.log] at h
    split at h
    · omega
    · exact False.elim (Nat.lt_irrefl 0 h)
  shrinks a _ := by omega

theorem log_exact : Implemented logRule where
  step p a _ := half p a
  count p a _ := positive p (minus p a (number p 1))

variable {X : Type} {r a b : X → ℕ} {u : X → Word}

theorem ceiling (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => (WidthProgram.ceiling (a x) (b x)).1) :=
  WordAlgorithmDescent.run divideRule divide_exact input A B

theorem log (input : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => (WidthProgram.log (a x)).1) :=
  WordAlgorithmDescent.run logRule log_exact input A (number input 0)

end OwfCommit.WordAlgorithmDiv
