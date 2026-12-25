import V19OutputProofFrame
import V19OutputProofBorn
import V19PadProofEmit
import V19DecodeProofBlock

/-! Uniform literals for the public header. All qubits of the old circuit,
all work qubits and the complete answer field are initialized to zero. -/
namespace OwfCommit.V19OutputProofPrep
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19UniformInverter (backend inputWord QuantumCode Readout PhysicalStep)

open TwoPhaseCommitment (splitTape)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open V19OutputProofFrame (frame)
open V19OutputProofBorn (prepare)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep)
open V19PadProofBasis (block)

theorem bytes {h : ℕ} (w q o : ℕ) (head : Bits h) :
    List.ofFn (frame w (Fin.append head (fun _ : Fin q => false)) (fun _ : Fin o => false)) =
      List.replicate (o+1) false ++ List.ofFn head ++ List.replicate (q+w) false := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate,V19OutputProofFrame.size]
    omega
  intro i hi hj
  rw [List.getElem_ofFn]
  change (if _h : i < o then false else
    if hi : o+1 ≤ i ∧ i < o+1+(h+q) then
      Fin.append head (fun _ : Fin q => false) ⟨i-(o+1),by omega⟩ else false) = _
  by_cases lo : i < o+1
  · rw [List.getElem_append_left (by simp only [List.length_append,List.length_replicate,List.length_ofFn]; omega),
        List.getElem_append_left (by simpa using lo),List.getElem_replicate]
    split
    · rfl
    · rw [dite_eq_right (by omega)]
  rw [dite_eq_right (by omega : ¬ i < o)]
  by_cases mid : i < o+1+h
  · rw [List.getElem_append_left (by simpa using mid), List.getElem_append_right (by simpa using lo),
      List.getElem_ofFn,dite_eq_left (by omega)]
    let j : Fin h := ⟨i-(o+1),by omega⟩
    refine (Fin.append_left head (fun _ : Fin q => false) j).trans ?_
    exact congrArg head (Fin.ext (by simp [j]))
  rw [List.getElem_append_right (by simp only [List.length_append,List.length_replicate,List.length_ofFn]; omega),
    List.getElem_replicate]
  split
  · let j : Fin q := ⟨i-(o+1)-h,by omega⟩
    refine Eq.trans (congrArg (Fin.append head (fun _ : Fin q => false))
      (show _ = Fin.natAdd h j from Fin.ext (by simp only [Fin.val_natAdd,j]; omega))) ?_
    exact Fin.append_right head (fun _ : Fin q => false) j
  · rfl

variable {X : Type} {r h q w o : X → ℕ} {u : X → Word}

theorem commands (head : ∀ i, Bits (h i)) (input : Fits r u)
    (H : Computes r u (digits h)) (O : Computes r u (digits o))
    (N : Computes r u (digits fun i => V19OutputProofFrame.size (h i+q i) (w i) (o i)))
    (A : Computes r u (fun i => List.ofFn (head i))) :
    Commands r u (fun i => (prepare
      (frame (w i) (Fin.append (head i) (fun _ : Fin (q i) => false))
        (fun _ : Fin (o i) => false))).map rawStep) := by
  have left := plus input O (number input 1)
  have right : Computes r u (digits fun i => q i+w i) := by
    apply V19RoutineProofSum.numEq (minus input N (plus input left H))
    intro i
    unfold V19OutputProofFrame.size
    omega
  let z := fun i => frame (w i) (Fin.append (head i) (fun _ : Fin (q i) => false))
    (fun _ : Fin (o i) => false)
  have prepared : Computes r u (fun i => List.ofFn (z i)) := by
    apply (cat input (cat input (uniformBits input left false) A) (uniformBits input right false)).output
    intro i
    exact (bytes _ _ _ _).symm
  have D := V19DecodeProofBlock.typed (b := fun i => block (z i)) input
    (V19PadProofEmit.prepare (x := z) input prepared) (fun _ => V19GateStream.decode_encode _)
  exact D.forward

end
end OwfCommit.V19OutputProofPrep

