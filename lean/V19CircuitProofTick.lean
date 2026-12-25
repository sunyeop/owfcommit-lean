import V19CircuitProofMove

/-! The exact layer implementing one tick of an arbitrary fixed Boolean-stack program. -/
namespace OwfCommit.V19CircuitProofTick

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

open private OwfCommit.V19ReversibleTransducerStep.controls
  OwfCommit.V19ReversibleTransducerStep.group from V19ReversibleTransducerStep

open V19ReversibleTransducerStep (clauses)

theorem columns (P : Program) (cap src target spare : ℕ) (w : Wire P cap) :
    column src target spare (clauses P cap (coord P cap w)) =
      (labels P).flatMap (fun q => column src target spare (OwfCommit.V19ReversibleTransducerStep.group w q)) := by
  simp only [column,clauses,Equiv.symm_apply_apply,List.flatMap_assoc]
  rfl

variable {X : Type} {r a n d s : X → ℕ} {u : X → Word}

theorem tick (input : Fits r u) (P : Program) (A : Computes r u (digits a))
    (N : Computes r u (digits n)) (D : Computes r u (digits d)) (S : Computes r u (digits s)) :
    Renders r u (fun x => layer (a x) (d x) (s x) (clauses P (n x))) := by
  apply V19CircuitProofLayout.emit input N P (fun x j => column (a x) (d x+j.val) (s x)
      (clauses P (n x) j))
  · intro q
    simp only [columns,pc_index]
    apply fixedTable input (labels P)
    exact fun old => V19CircuitProofControl.counter input P A N
      (plus input D (number input (pcIndex P q))) S old q
  · intro k b
    simp only [columns,cell_index]
    have L := plus input N (number input 1)
    have h := room input L
    have pos := V19CircuitProofTable.index input L
    have j := location h (lift input L N) P k pos b
    apply fixedTable h (labels P)
    exact fun old => V19CircuitProofMove.moving h P (lift input L A) (lift input L N)
      (plus h (lift input L D) j) (fun i => s i.1) old k (fun i => i.2) pos b

end OwfCommit.V19CircuitProofTick
