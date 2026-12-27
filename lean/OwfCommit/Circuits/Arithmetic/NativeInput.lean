import OwfCommit.Circuits.Arithmetic.Layout
import OwfCommit.OneWayness.ReversibleOWFInput

/-! Emit the unary prefix, delimiter and direct input wiring of the native classical evaluator. -/
namespace OwfCommit.GateArithmeticNativeInput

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ReversibleOWFInput.inputTests
  OwfCommit.ReversibleOWFInput.initWire
  OwfCommit.ReversibleOWFInput.init_coord from OwfCommit.OneWayness.ReversibleOWFInput

open ReversibleOWFInput (init)

variable {X : Type} {r n c d t : X → ℕ} {u : X → Word}

theorem stream (input : Fits r u) (N : Computes r u (digits n)) (I : Computes r u (digits c))
    (T : Computes r u (digits t)) (s : X → ℕ) (b : Bool) :
    Renders r u (fun x => column 0 (t x) (s x) (OwfCommit.ReversibleOWFInput.inputTests (n x) (c x) b)) := by
  have H := plus input N (number input 1)
  have L := plus input H N
  have on := GateArithmeticClause.none input T s
  have off := fixed input []
  cases b with
  | false =>
    apply (before input I L on off).output
    intro x
    by_cases lt : c x < n x+1+n x
    · simp only [OwfCommit.ReversibleOWFInput.inputTests,lt,dite_true,ite_true,Bool.false_eq_true,ite_false,
        column,List.flatMap_singleton]
      rfl
    · simp only [OwfCommit.ReversibleOWFInput.inputTests,lt,dite_false,ite_false,column,List.flatMap_nil]
  | true =>
    have copy := GateArithmeticClause.one input T s
      (plus input (number input 0) (minus input I H))
    have data := before input I N on (whenSame input I N off copy)
    apply (before input I L data off).output
    intro x
    by_cases lt : c x < n x+1+n x
    · simp only [OwfCommit.ReversibleOWFInput.inputTests,lt,dite_true,ite_true]
      by_cases head : c x < n x
      · simp only [head,dite_true,ite_true,column,List.flatMap_singleton]
        rfl
      · simp only [head,dite_false,ite_false]
        by_cases sep : c x = n x
        · simp only [sep,dite_true,ite_true,column,List.flatMap_nil]
        · simp only [sep,dite_false,ite_false,column,List.flatMap_singleton]
          rfl
    · simp only [OwfCommit.ReversibleOWFInput.inputTests,lt,dite_false,ite_false,column,List.flatMap_nil]

theorem initial (input : Fits r u) (P : Program) (N : Computes r u (digits n))
    (C : Computes r u (digits c)) (D : Computes r u (digits d)) (s : X → ℕ) :
    Renders r u (fun x => layer 0 (d x) (s x) (init P (n x) (c x))) := by
  apply GateArithmeticLayout.emit input C P (fun x j => column 0 (d x+j.val) (s x)
    (init P (n x) (c x) j))
  · intro q
    simp only [OwfCommit.ReversibleOWFInput.init_coord,pc_index]
    by_cases h : q = some 0
    · simp only [OwfCommit.ReversibleOWFInput.initWire,ite_eq_left h,column,List.flatMap_singleton]
      exact GateArithmeticClause.none input (plus input D (number input (pcIndex P q))) s
    · simp only [OwfCommit.ReversibleOWFInput.initWire,ite_eq_right h,column,List.flatMap_nil]
      exact fixed input []
  · intro k b
    simp only [OwfCommit.ReversibleOWFInput.init_coord,cell_index]
    have L := plus input C (number input 1)
    have h := room input L
    have pos := GateArithmeticTable.index input L
    cases k with
    | inr => exact fixed h []
    | inl k =>
      by_cases e : k = 0
      · simp only [OwfCommit.ReversibleOWFInput.initWire,ite_eq_left e]
        have j := location h (lift input L C) P (.inl k) pos b
        exact stream h (lift input L N) pos (plus h (lift input L D) j) (fun i => s i.1) b
      · simp only [OwfCommit.ReversibleOWFInput.initWire,ite_eq_right e,column,List.flatMap_nil]
        exact fixed h []

end OwfCommit.GateArithmeticNativeInput
