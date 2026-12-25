import V19CircuitProofControl

/-! Emit the data moves for ordinary, clock and output stacks. The empty cell at a pop boundary is handled explicitly. -/
namespace OwfCommit.V19CircuitProofMove

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FiniteGateSet V19PhaseProofBits
open V19GateStream (unary)
open V19CircuitProofPacket
open V19UniformWordMachine V19CircuitProofLogic
open V19ReversibleTransducerStep (Label Stack Bank Wire width coord pc cell outputBank clockBank)
open V19ReversibleTransducerLogic (Test)
open V19CircuitProofCoord V19CircuitProofTable
open V19CircuitProofLayout
open V19CircuitProofControl
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19ReversibleTransducerStep.Condition
  OwfCommit.V19ReversibleTransducerStep.Condition.yes
  OwfCommit.V19ReversibleTransducerStep.guarded
  OwfCommit.V19ReversibleTransducerStep.group
  OwfCommit.V19ReversibleTransducerStep.move
  OwfCommit.V19ReversibleTransducerStep.moveRules
  OwfCommit.V19ReversibleTransducerStep.Move
  OwfCommit.V19ReversibleTransducerStep.Move.keep
  OwfCommit.V19ReversibleTransducerStep.Move.push
  OwfCommit.V19ReversibleTransducerStep.Move.pop
  OwfCommit.V19ReversibleTransducerStep.when from V19ReversibleTransducerStep

variable {X : Type} {r a n t s : X → ℕ} {u : X → Word}

theorem moving (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (T : Computes r u (digits t)) (s : X → ℕ)
    (old : Option (Label P)) (k : Bank P) (i : ∀ x, Fin (n x+1))
    (I : Computes r u (digits fun x => (i x).val)) (b : Bool) :
    Renders r u (fun x => column (a x) (t x) (s x) (OwfCommit.V19ReversibleTransducerStep.group (cell k (i x) b) old)) := by
  have Q := plus input A (number input (pcIndex P old))
  let code := fun x (c : OwfCommit.V19ReversibleTransducerStep.Condition P (n x)) => row (a x) (t x) (s x) old c
  let copy := fun x (j : ℕ) => clause (t x) (s x)
    [(a x+pcIndex P old,true),(a x+offset P (n x) k j b,true)]
  have read {j : X → ℕ} (J : Computes r u (digits j)) :
      Renders r u (fun x => copy x (j x)) :=
    V19CircuitProofClause.two input T s Q (plus input A (location input N P k J b)) true
  change Renders r u (fun x => ((OwfCommit.V19ReversibleTransducerStep.moveRules k (i x) b (OwfCommit.V19ReversibleTransducerStep.move old k)).map (OwfCommit.V19ReversibleTransducerStep.guarded old)).flatMap
      (fun v => clause (t x) (s x) (atoms (a x) v)))
  simp only [List.flatMap_map]
  change Renders r u (fun x => (OwfCommit.V19ReversibleTransducerStep.moveRules k (i x) b (OwfCommit.V19ReversibleTransducerStep.move old k)).flatMap (code x))
  cases OwfCommit.V19ReversibleTransducerStep.move old k with
  | keep =>
    simp only [OwfCommit.V19ReversibleTransducerStep.moveRules,List.flatMap_singleton]
    exact read I
  | push bit =>
    have start := conditional input ((if b then bit else true) = true)
      (fun x => OwfCommit.V19ReversibleTransducerStep.Condition.yes (P := P) (cap := n x)) code (V19CircuitProofClause.one input T s Q)
    apply (V19CircuitProofPacket.select input I (read (minus input I (number input 1))) start).output
    intro x
    generalize i x = j
    cases j using Fin.cases with
    | zero => simp only [Fin.val_zero,lt_self_iff_false,ite_false,OwfCommit.V19ReversibleTransducerStep.moveRules,Fin.cases_zero]
    | succ j =>
      simp only [Fin.val_succ,Nat.zero_lt_succ,ite_true,OwfCommit.V19ReversibleTransducerStep.moveRules,Fin.cases_succ,
        List.flatMap_singleton,Nat.add_sub_cancel]
      rfl
  | pop =>
    have next := plus input I (number input 1)
    apply (before input next (plus input N (number input 1)) (read next) (fixed input [])).output
    intro x
    by_cases h : (i x).val+1 < n x+1
    · simp only [OwfCommit.V19ReversibleTransducerStep.moveRules,dite_eq_left h,ite_eq_left h,List.flatMap_singleton]
      rfl
    · simp only [OwfCommit.V19ReversibleTransducerStep.moveRules,dite_eq_right h,ite_eq_right h,List.flatMap_nil]

end OwfCommit.V19CircuitProofMove
