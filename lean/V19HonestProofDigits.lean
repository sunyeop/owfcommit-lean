import V19HonestProofPrograms

/-! Recover the source, every internal threshold and the root threshold from the original scheduled index. -/
namespace OwfCommit.V19HonestProofDigits

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19Parameters V19HonestProofLevels V19HonestProofSeeds
open V19HonestProofMaximum (usage maxSender)
open V19HonestProofCalendar (rowBits exchange coins charge line phase)
open V19HonestProofCompute V19HonestProofGrid
open V19HonestProofMeasure (grid repeats measure exchanges)
open V19PublicKey V19IndexedWireHash
open V19RoutineProofSum (floor)
open NativeHonestTree (NodeSpec Shape)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19Grid.digits from V19Grid

theorem digit {m : ℕ} (i : Fin (7^m)) (j : Fin m) :
    ((OwfCommit.V19Grid.digits m).symm i j).val = (i.val / 7^j.val)%7 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pow_zero,Nat.div_one,OwfCommit.V19Grid.digits]
      rfl
    | succ j =>
      rw [Fin.val_succ,pow_succ' 7 j.val,← Nat.div_div_eq_div_mul,OwfCommit.V19Grid.digits]
      let z := finCongr (pow_succ 7 m) i
      exact ih (finProdFinEquiv.symm z).1 j

def base (n N i : ℕ) := i/(N+1) / 7^depth n
def root (N i : ℕ) := i%(N+1)
def mid (n N i j : ℕ) := ((i/(N+1))%7^depth n / 7^j)%7

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (K : V19Grid.KeyWire F) (f : FunctionFamily d)
    {n : ℕ} (h : output n 0 < n) (i : Fin ((V19Grid.schedule K f).componentsPred n+1))

theorem source_value :
    (V19Grid.thresholdAt K f n h i).1.val = base n (V19Grid.rootPred F n+1) i.val := rfl

theorem root_value :
    (V19Grid.thresholdAt K f n h i).2.2.val = root (V19Grid.rootPred F n+1) i.val := rfl

theorem mid_value (j : Fin (depth n)) :
    ((V19Grid.thresholdAt K f n h i).2.1 j).val = mid n (V19Grid.rootPred F n+1) i.val j.val := by
  let z : Fin (n*7^depth n*((V19Grid.rootPred F n+1)+1)) :=
    ⟨i.val,by
      apply lt_of_lt_of_eq i.isLt
      rw [V19Grid.componentsPred_normal K f n h,Nat.sub_add_cancel (V19Grid.gridCount_pos h)]
      rfl⟩
  exact digit (finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2 j

variable {X : Type} {r m a l j : X → ℕ} {u : X → Word}

theorem source_code (input : Fits r u) (N : Computes r u (digits m)) (A : Computes r u (digits a))
    (I : Computes r u (digits l)) : Computes r u (digits fun x => base (m x) (a x) (l x)) :=
  V19RoutineProofSum.floor input (V19RoutineProofSum.floor input I (plus input A (number input 1)))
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
  have d := V19RoutineProofSum.floor input I (plus input A (number input 1))
  exact modulo input (V19RoutineProofSum.floor input (modulo input d base7) lower) (number input 7)

end OwfCommit.V19HonestProofDigits
