import OwfCommit.Protocol.HonestImplementation.Programs

/-! Recover the source, every internal threshold and the root threshold from the original scheduled index. -/
namespace OwfCommit.HonestImplementationDigits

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
open HonestImplementationCompute HonestImplementationGrid
open HonestImplementationMeasure (grid repeats measure exchanges)
open PublicHashKey IndexedWireHash
open WordAlgorithmSum (floor)
open NativeHonestTree (NodeSpec Shape)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ProtocolGrid.digits from OwfCommit.Trees.ProtocolGrid

theorem digit {m : ℕ} (i : Fin (7^m)) (j : Fin m) :
    ((OwfCommit.ProtocolGrid.digits m).symm i j).val = (i.val / 7^j.val)%7 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pow_zero,Nat.div_one,OwfCommit.ProtocolGrid.digits]
      rfl
    | succ j =>
      rw [Fin.val_succ,pow_succ' 7 j.val,← Nat.div_div_eq_div_mul,OwfCommit.ProtocolGrid.digits]
      let z := finCongr (pow_succ 7 m) i
      exact ih (finProdFinEquiv.symm z).1 j

def base (n N i : ℕ) := i/(N+1) / 7^depth n
def root (N i : ℕ) := i%(N+1)
def mid (n N i j : ℕ) := ((i/(N+1))%7^depth n / 7^j)%7

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
    {n : ℕ} (h : output n 0 < n) (i : Fin ((ProtocolGrid.schedule K f).componentsPred n+1))

theorem source_value :
    (ProtocolGrid.thresholdAt K f n h i).1.val = base n (ProtocolGrid.rootPred F n+1) i.val := rfl

theorem root_value :
    (ProtocolGrid.thresholdAt K f n h i).2.2.val = root (ProtocolGrid.rootPred F n+1) i.val := rfl

theorem mid_value (j : Fin (depth n)) :
    ((ProtocolGrid.thresholdAt K f n h i).2.1 j).val = mid n (ProtocolGrid.rootPred F n+1) i.val j.val := by
  let z : Fin (n*7^depth n*((ProtocolGrid.rootPred F n+1)+1)) :=
    ⟨i.val,by
      apply lt_of_lt_of_eq i.isLt
      rw [ProtocolGrid.componentsPred_normal K f n h,Nat.sub_add_cancel (ProtocolGrid.gridCount_pos h)]
      rfl⟩
  exact digit (finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2 j

variable {X : Type} {r m a l j : X → ℕ} {u : X → Word}

theorem source_code (input : Fits r u) (N : Computes r u (digits m)) (A : Computes r u (digits a))
    (I : Computes r u (digits l)) : Computes r u (digits fun x => base (m x) (a x) (l x)) :=
  WordAlgorithmSum.floor input (WordAlgorithmSum.floor input I (plus input A (number input 1)))
    (septenary input (logTwo input N) (bound7 input N))

theorem root_code (input : Fits r u) (A : Computes r u (digits a)) (I : Computes r u (digits l)) :
    Computes r u (digits fun x => root (a x) (l x)) :=
  modulo input I (plus input A (number input 1))

theorem mid_code (input : Fits r u) (N : Computes r u (digits m)) (A : Computes r u (digits a))
    (I : Computes r u (digits l)) (J : Computes r u (digits j)) (ok : ∀ x, j x ≤ depth (m x)) :
    Computes r u (digits fun x => mid (m x) (a x) (l x) (j x)) := by
  have p := bound7 input N
  have base7 := septenary input (logTwo input N) p
  have lower := septenary input J (p.mono fun x => Nat.pow_le_pow_right (by decide : 0 < 7) (ok x))
  have d := WordAlgorithmSum.floor input I (plus input A (number input 1))
  exact modulo input (WordAlgorithmSum.floor input (modulo input d base7) lower) (number input 7)

end OwfCommit.HonestImplementationDigits
