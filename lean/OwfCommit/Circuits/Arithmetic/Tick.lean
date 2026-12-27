import OwfCommit.Circuits.Arithmetic.Move

/-! The exact layer implementing one tick of an arbitrary fixed Boolean-stack program. -/
namespace OwfCommit.GateArithmeticTick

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

open private OwfCommit.ReversibleTransducerStep.controls
  OwfCommit.ReversibleTransducerStep.group from OwfCommit.Machines.ReversibleTransducerStep

open ReversibleTransducerStep (clauses)

theorem columns (P : Program) (cap src target spare : ℕ) (w : Wire P cap) :
    column src target spare (clauses P cap (coord P cap w)) =
      (labels P).flatMap (fun q => column src target spare (OwfCommit.ReversibleTransducerStep.group w q)) := by
  simp only [column,clauses,Equiv.symm_apply_apply,List.flatMap_assoc]
  rfl

variable {X : Type} {r a n d s : X → ℕ} {u : X → Word}

theorem tick (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (D : Computes r u (digits d)) (S : Computes r u (digits s)) :
    Renders r u (fun x => layer (a x) (d x) (s x) (clauses P (n x))) := by
  apply GateArithmeticLayout.emit input N P (fun x j => column (a x) (d x+j.val) (s x)
      (clauses P (n x) j))
  · intro q
    simp only [columns,pc_index]
    apply fixedTable input (labels P)
    exact fun old => GateArithmeticControl.counter input P A N
      (plus input D (number input (pcIndex P q))) S old q
  · intro k b
    simp only [columns,cell_index]
    have L := plus input N (number input 1)
    have h := room input L
    have pos := GateArithmeticTable.index input L
    have j := location h (lift input L N) P k pos b
    apply fixedTable h (labels P)
    exact fun old => GateArithmeticMove.moving h P (lift input L A) (lift input L N)
      (plus h (lift input L D) j) (fun i => s i.1) old k (fun i => i.2) pos b

end OwfCommit.GateArithmeticTick
