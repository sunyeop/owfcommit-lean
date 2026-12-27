import OwfCommit.Circuits.Arithmetic.Control

/-! Emit the data moves for ordinary, clock and output stacks. The empty cell at a pop boundary is handled explicitly. -/
namespace OwfCommit.GateArithmeticMove

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FiniteGateSet RewindCompilerBits
open GateStream (unary)
open GateArithmeticPacket
open UniformWordMachine GateArithmeticLogic
open ReversibleTransducerStep (Label Stack Bank Wire width coord pc cell outputBank clockBank)
open ReversibleTransducerLogic (Test)
open GateArithmeticCoord GateArithmeticTable
open GateArithmeticLayout
open GateArithmeticControl
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ReversibleTransducerStep.Condition
  OwfCommit.ReversibleTransducerStep.Condition.yes
  OwfCommit.ReversibleTransducerStep.guarded
  OwfCommit.ReversibleTransducerStep.group
  OwfCommit.ReversibleTransducerStep.move
  OwfCommit.ReversibleTransducerStep.moveRules
  OwfCommit.ReversibleTransducerStep.Move
  OwfCommit.ReversibleTransducerStep.Move.keep
  OwfCommit.ReversibleTransducerStep.Move.push
  OwfCommit.ReversibleTransducerStep.Move.pop
  OwfCommit.ReversibleTransducerStep.when from OwfCommit.Machines.ReversibleTransducerStep

variable {X : Type} {r a n t s : X → ℕ} {u : X → Word}

theorem moving (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (T : Computes r u (digits t)) (s : X → ℕ)
    (old : Option (Label P)) (k : Bank P) (i : ∀ x, Fin (n x+1))
    (I : Computes r u (digits fun x => (i x).val)) (b : Bool) :
    Renders r u (fun x => column (a x) (t x) (s x) (OwfCommit.ReversibleTransducerStep.group (cell k (i x) b) old)) := by
  have Q := plus input A (number input (pcIndex P old))
  let code := fun x (c : OwfCommit.ReversibleTransducerStep.Condition P (n x)) => row (a x) (t x) (s x) old c
  let copy := fun x (j : ℕ) => clause (t x) (s x)
    [(a x+pcIndex P old,true),(a x+offset P (n x) k j b,true)]
  have read {j : X → ℕ} (J : Computes r u (digits j)) :
      Renders r u (fun x => copy x (j x)) :=
    GateArithmeticClause.two input T s Q (plus input A (location input N P k J b)) true
  change Renders r u (fun x => ((OwfCommit.ReversibleTransducerStep.moveRules k (i x) b (OwfCommit.ReversibleTransducerStep.move old k)).map (OwfCommit.ReversibleTransducerStep.guarded old)).flatMap
      (fun v => clause (t x) (s x) (atoms (a x) v)))
  simp only [List.flatMap_map]
  change Renders r u (fun x => (OwfCommit.ReversibleTransducerStep.moveRules k (i x) b (OwfCommit.ReversibleTransducerStep.move old k)).flatMap (code x))
  cases OwfCommit.ReversibleTransducerStep.move old k with
  | keep =>
    simp only [OwfCommit.ReversibleTransducerStep.moveRules,List.flatMap_singleton]
    exact read I
  | push bit =>
    have start := conditional input ((if b then bit else true) = true)
      (fun x => OwfCommit.ReversibleTransducerStep.Condition.yes (P := P) (cap := n x)) code (GateArithmeticClause.one input T s Q)
    apply (GateArithmeticPacket.select input I (read (minus input I (number input 1))) start).output
    intro x
    generalize i x = j
    cases j using Fin.cases with
    | zero => simp only [Fin.val_zero,lt_self_iff_false,ite_false,OwfCommit.ReversibleTransducerStep.moveRules,Fin.cases_zero]
    | succ j =>
      simp only [Fin.val_succ,Nat.zero_lt_succ,ite_true,OwfCommit.ReversibleTransducerStep.moveRules,Fin.cases_succ,
        List.flatMap_singleton,Nat.add_sub_cancel]
      rfl
  | pop =>
    have next := plus input I (number input 1)
    apply (before input next (plus input N (number input 1)) (read next) (fixed input [])).output
    intro x
    by_cases h : (i x).val+1 < n x+1
    · simp only [OwfCommit.ReversibleTransducerStep.moveRules,dite_eq_left h,ite_eq_left h,List.flatMap_singleton]
      rfl
    · simp only [OwfCommit.ReversibleTransducerStep.moveRules,dite_eq_right h,ite_eq_right h,List.flatMap_nil]

end OwfCommit.GateArithmeticMove
