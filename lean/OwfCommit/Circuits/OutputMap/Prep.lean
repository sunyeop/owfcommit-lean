import OwfCommit.Circuits.OutputMap.Frame
import OwfCommit.Circuits.OutputMap.Born
import OwfCommit.OneWayness.Normalization.Emit
import OwfCommit.Simulation.VerifierInput.Block

/-! Uniform literals for the public header. All qubits of the old circuit,
all work qubits and the complete answer field are initialized to zero. -/
namespace OwfCommit.SamplerOutputPrep
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open UniformInverter (backend inputWord QuantumCode Readout PhysicalStep)

open TwoPhaseCommitment (splitTape)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open SamplerOutputFrame (frame)
open SamplerOutputBorn (prepare)
open VerifierInputList (Commands)
open GateStream (rawStep)
open NormalizationBasis (block)

theorem bytes {h : ℕ} (w q o : ℕ) (head : Bits h) :
    List.ofFn (frame w (Fin.append head (fun _ : Fin q => false)) (fun _ : Fin o => false)) =
      List.replicate (o+1) false ++ List.ofFn head ++ List.replicate (q+w) false := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate,SamplerOutputFrame.size]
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
    (N : Computes r u (digits fun i => SamplerOutputFrame.size (h i+q i) (w i) (o i)))
    (A : Computes r u (fun i => List.ofFn (head i))) :
    Commands r u (fun i => (prepare
      (frame (w i) (Fin.append (head i) (fun _ : Fin (q i) => false))
        (fun _ : Fin (o i) => false))).map rawStep) := by
  have left := plus input O (number input 1)
  have right : Computes r u (digits fun i => q i+w i) := by
    apply WordAlgorithmSum.numEq (minus input N (plus input left H))
    intro i
    unfold SamplerOutputFrame.size
    omega
  let z := fun i => frame (w i) (Fin.append (head i) (fun _ : Fin (q i) => false))
    (fun _ : Fin (o i) => false)
  have prepared : Computes r u (fun i => List.ofFn (z i)) := by
    apply (cat input (cat input (uniformBits input left false) A) (uniformBits input right false)).output
    intro i
    exact (bytes _ _ _ _).symm
  have D := VerifierInputBlock.typed (b := fun i => block (z i)) input
    (NormalizationEmit.prepare (x := z) input prepared) (fun _ => GateStream.decode_encode _)
  exact D.forward

end
end OwfCommit.SamplerOutputPrep
