import V19DecodeProofField

/-! Validate every operand against the declared width, including all three distinctness requirements for Toffoli. -/
namespace OwfCommit.V19DecodeProofStep

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame (leading leading_pack)
open V19RoutineProofScan (prefixLen wrap project)
open V19RoutineProofSequence (serial chunk total cost Data)
open V19FiniteGateSet
open V19GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofField (tag flag after gate peek first suffix unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}

theorem dispatch (input : Fits r u) (V : Computes r u v) {out : X → Raw → Word}
    (H : Computes r u (fun x => out x (.h (leading ((v x).drop 4)))))
    (T : Computes r u (fun x => out x (.t (leading ((v x).drop 4)))))
    (F : Computes r u (fun x => out x (.x (leading ((v x).drop 4)))))
    (C : Computes r u (fun x => out x (.cnot (leading ((v x).drop 4))
      (leading (after ((v x).drop 4))))))
    (D : Computes r u (fun x => out x (.toffoli (leading ((v x).drop 4))
      (leading (after ((v x).drop 4))) (leading (after (after ((v x).drop 4))))))) :
    Computes r u (fun x => out x (peek (v x)).gate) := by
  have tagEq := fun op : Word => words input (take input V (number input 3)) (literal input op)
  apply (iteWord input (tagEq [false,false,false]) H
    (iteWord input (tagEq [false,false,true]) T
      (iteWord input (tagEq [false,true,false]) F
        (iteWord input (tagEq [false,true,true]) C D)))).output
  intro x
  simp only [peek,gate,tag,apply_ite (out x)]

theorem encode (input : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => encodeStep (peek (v x))) := by
  have hd := fun op : Word => cat input (literal input op) (first input (drop input V (number input 3)))
  have fields := drop input V (number input 4)
  have A := unary input (prefixLen input fields)
  have B := unary input (prefixLen input (suffix input fields))
  have C := unary input (prefixLen input (suffix input (suffix input fields)))
  have Z := literal input []
  apply dispatch input V (out := fun x g => encodeStep ⟨g,(peek (v x)).inverse⟩)
  · exact (cat input (hd [false,false,false]) (cat input A Z)).output (fun _ => rfl)
  · exact (cat input (hd [false,false,true]) (cat input A Z)).output (fun _ => rfl)
  · exact (cat input (hd [false,true,false]) (cat input A Z)).output (fun _ => rfl)
  · exact (cat input (hd [false,true,true]) (cat input A (cat input B Z))).output (fun _ => rfl)
  · exact (cat input (hd [true,false,false]) (cat input A (cat input B (cat input C Z)))).output (fun _ => rfl)

theorem valid (input : Fits r u) (V : Computes r u v) (Q : Computes r u (digits q)) :
    Computes r u (fun x => [(peek (v x)).gate.valid (q x)]) := by
  have fields := drop input V (number input 4)
  have A := prefixLen input fields
  have B := prefixLen input (suffix input fields)
  have C := prefixLen input (suffix input (suffix input fields))
  have firstOk := natLt input A Q
  have secondOk := natLt input B Q
  have thirdOk := natLt input C Q
  have AB := V19RoutineProofPredicate.not input (natEq input A B)
  have AC := V19RoutineProofPredicate.not input (natEq input A C)
  have BC := V19RoutineProofPredicate.not input (natEq input B C)
  apply dispatch input V (out := fun x g => [g.valid (q x)])
  · simp only [Raw.valid_h]; exact firstOk
  · simp only [Raw.valid_t]; exact firstOk
  · simp only [Raw.valid_x]; exact firstOk
  · simp only [Raw.valid_cnot]
    exact V19RoutineProofPredicate.and input firstOk (V19RoutineProofPredicate.and input secondOk AB)
  · simp only [Raw.valid_toffoli]
    exact V19RoutineProofPredicate.and input firstOk (V19RoutineProofPredicate.and input secondOk
      (V19RoutineProofPredicate.and input thirdOk (V19RoutineProofPredicate.and input AB
        (V19RoutineProofPredicate.and input AC BC))))

end OwfCommit.V19DecodeProofStep
