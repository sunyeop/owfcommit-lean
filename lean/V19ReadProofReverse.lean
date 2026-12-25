import V19DecodeProofBlock
import V19SelectProofCommands
import V19UniformInverter

/-! Reconstruct chronological and rewind instruction sequences on a uniform word machine. -/
namespace OwfCommit.V19ReadProofReverse

open V19StackProofCode V19StackProofUnary
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofLoop
open V19CircuitProofTable (room index source extended)
open V19RoutineProofSlice (take drop)
open V19CircuitProofPacket (cat)
open V19RoutineProofSequence (serial)
open V19RoutineProofList (concatenate)
open V19GateStream (Block rawStep encodeStep)
open V19FiniteGateSet (RawStep)
open V19DecodeProofList (Commands)
open V19DecodeProofBlock (Fields)
open V19DecodeProofField (flag first)
open V19SelectProofCommands (Byte)
open V19UniformInverter (PhysicalStep Mode blockWord)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def invert (s : RawStep) : RawStep := ⟨s.gate,!s.inverse⟩

theorem encoding (s : RawStep) :
    ((encodeStep s).take 3 ++ [!(flag ((encodeStep s).drop 3))]) ++
      (encodeStep s).drop 4 = encodeStep (invert s) := by
  obtain ⟨g,b⟩ := s
  cases g <;> cases b <;> rfl

variable {X : Type} {r : X → ℕ} {u : X → Word}

theorem adjoint {s : X → RawStep} (input : Fits r u) (S : Byte r u s) :
    Byte r u (fun x => invert (s x)) := by
  have G := V19HonestProofBits.neg input (first input (drop input S (number input 3)))
  exact (cat input (cat input (take input S (number input 3)) G)
    (drop input S (number input 4))).output (fun x => encoding (s x))

theorem reversed (l : List RawStep) :
    List.ofFn (fun j : Fin l.length => invert (l.get j.rev)) = l.reverse.map invert := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [Fin.rev,Nat.sub_sub,Nat.add_comm 1]

theorem inverse {l : X → List RawStep} (input : Fits r u) (L : Commands r u l) :
    Commands r u (fun x => (l x).reverse.map invert) := by
  let m := fun x => (l x).length
  let p := fun i : Range m => i.1
  have N := V19RoutineProofSequence.count input L
  have h := room input N
  have U := V19RoutineProofPair.tail h
  have J : Computes (source m r) (extended m u) (digits fun i => i.2.rev.val) :=
    V19RoutineProofSub.minus h (V19CircuitProofTable.lift input N N)
      (plus h (index input N) (number h 1))
  have E := V19RoutineProofSequence.get h (l := fun i => l i.1) (e := fun _ => encodeStep)
    (i := fun i => i.2.rev) (U.seq (L.restrict p)) J
  have H := V19RoutineProofData.vector (e := fun _ => encodeStep)
    (b := fun x j => invert ((l x).get j.rev)) input N
    (adjoint h (s := fun i : Range m => (l i.1).get i.2.rev) E)
  exact H.output (fun x => congrArg (serial encodeStep) (reversed (l x)))

theorem inverse_map {q : ℕ} (l : List (PhysicalStep q)) :
    (l.reverse.map (fun s => (s.1,!s.2))).map rawStep = (l.map rawStep).reverse.map invert := by
  rw [← List.map_reverse,List.map_map,List.map_map]
  rfl

theorem commands (mode : Mode) {b : X → Block} (input : Fits r u) (F : Fields r u b) :
    Commands r u (fun x => (blockWord mode (b x)).map rawStep) := by
  cases mode <;> simp only [blockWord,List.map_append,inverse_map]
  · exact concatenate input F.forward (concatenate input F.matchPhase F.zeroPhase)
  · exact concatenate input F.forward (concatenate input F.matchPhase
      (concatenate input (inverse input F.forward) (concatenate input F.zeroPhase F.forward)))

end OwfCommit.V19ReadProofReverse
