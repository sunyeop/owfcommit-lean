import V19CircuitProofLayout
import V19ReversibleOWFInput

/-! Emit the unary prefix, delimiter and direct input wiring of the native classical evaluator. -/
namespace OwfCommit.V19CircuitProofNativeInput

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19ReversibleOWFInput.inputTests
  OwfCommit.V19ReversibleOWFInput.initWire
  OwfCommit.V19ReversibleOWFInput.init_coord from V19ReversibleOWFInput

open V19ReversibleOWFInput (init)

variable {X : Type} {r n c d t : X → ℕ} {u : X → Word}

theorem stream (input : Fits r u) (N : Computes r u (digits n)) (I : Computes r u (digits c))
    (T : Computes r u (digits t)) (s : X → ℕ) (b : Bool) :
    Renders r u (fun x => column 0 (t x) (s x) (OwfCommit.V19ReversibleOWFInput.inputTests (n x) (c x) b)) := by
  have H := plus input N (number input 1)
  have L := plus input H N
  have on := V19CircuitProofClause.none input T s
  have off := fixed input []
  cases b with
  | false =>
    apply (before input I L on off).output
    intro x
    by_cases lt : c x < n x+1+n x
    · simp only [OwfCommit.V19ReversibleOWFInput.inputTests,lt,dite_true,ite_true,Bool.false_eq_true,ite_false,
        column,List.flatMap_singleton]
      rfl
    · simp only [OwfCommit.V19ReversibleOWFInput.inputTests,lt,dite_false,ite_false,column,List.flatMap_nil]
  | true =>
    have copy := V19CircuitProofClause.one input T s
      (plus input (number input 0) (minus input I H))
    have data := before input I N on (whenSame input I N off copy)
    apply (before input I L data off).output
    intro x
    by_cases lt : c x < n x+1+n x
    · simp only [OwfCommit.V19ReversibleOWFInput.inputTests,lt,dite_true,ite_true]
      by_cases head : c x < n x
      · simp only [head,dite_true,ite_true,column,List.flatMap_singleton]
        rfl
      · simp only [head,dite_false,ite_false]
        by_cases sep : c x = n x
        · simp only [sep,dite_true,ite_true,column,List.flatMap_nil]
        · simp only [sep,dite_false,ite_false,column,List.flatMap_singleton]
          rfl
    · simp only [OwfCommit.V19ReversibleOWFInput.inputTests,lt,dite_false,ite_false,column,List.flatMap_nil]

theorem initial (input : Fits r u) (P : Program) (N : Computes r u (digits n))
    (C : Computes r u (digits c)) (D : Computes r u (digits d)) (s : X → ℕ) :
    Renders r u (fun x => layer 0 (d x) (s x) (init P (n x) (c x))) := by
  apply V19CircuitProofLayout.emit input C P (fun x j => column 0 (d x+j.val) (s x)
    (init P (n x) (c x) j))
  · intro q
    simp only [OwfCommit.V19ReversibleOWFInput.init_coord,pc_index]
    by_cases h : q = some 0
    · simp only [OwfCommit.V19ReversibleOWFInput.initWire,ite_eq_left h,column,List.flatMap_singleton]
      exact V19CircuitProofClause.none input (plus input D (number input (pcIndex P q))) s
    · simp only [OwfCommit.V19ReversibleOWFInput.initWire,ite_eq_right h,column,List.flatMap_nil]
      exact fixed input []
  · intro k b
    simp only [OwfCommit.V19ReversibleOWFInput.init_coord,cell_index]
    have L := plus input C (number input 1)
    have h := room input L
    have pos := V19CircuitProofTable.index input L
    cases k with
    | inr => exact fixed h []
    | inl k =>
      by_cases e : k = 0
      · simp only [OwfCommit.V19ReversibleOWFInput.initWire,ite_eq_left e]
        have j := location h (lift input L C) P (.inl k) pos b
        exact stream h (lift input L N) pos (plus h (lift input L D) j) (fun i => s i.1) b
      · simp only [OwfCommit.V19ReversibleOWFInput.initWire,ite_eq_right e,column,List.flatMap_nil]
        exact fixed h []

end OwfCommit.V19CircuitProofNativeInput
