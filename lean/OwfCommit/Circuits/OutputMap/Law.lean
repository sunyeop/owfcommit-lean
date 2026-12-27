import OwfCommit.Circuits.OutputMap.Born
import OwfCommit.Circuits.OutputMap.Frame
import OwfCommit.Circuits.OutputMap.Task
import OwfCommit.Hashing.LengthPreserving.Read

/-! The original gates act on the end of the framed input. The output
processor subsequently writes the new readout flag and payload in front. -/
namespace OwfCommit.SamplerOutputLaw
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open UniformInverter (backend inputWord QuantumCode Readout PhysicalStep)
open NormalizationInput (Uniform wire_eq)
open TwoPhaseCommitment (splitTape)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open SamplerOutputFrame (size frame source processor work)
open SamplerOutputBorn (prepare)
open SamplerOutputTask (header payload Correct answer)
open FiniteGateSet (basis)
open UniformInverter (runBlock blockWord)
open CircuitWiring (rename)
open NormalizationBasis (layout)
open GateStream (Block)

variable {a b v : ℕ → ℕ} {h q : ℕ}

def init (M : Machine) (o q : ℕ) (head : Bits h) :=
  frame (work M (h+q)) (Fin.append head (fun _ : Fin q => false)) (fun _ : Fin o => false)

def circuit (M : Machine) (o : ℕ) (head : Bits h) (W : List (PhysicalStep q)) : Block :=
  let m := h+q
  let w := work M m
  ⟨size m w o,prepare (init M o q head) ++ (rename (source h q w o) W ++ processor M m o),[],[]⟩

theorem law (M : Machine) (f : ∀ n, Bits (a n) → Bits (b n) → Bits (v n))
    (R : Readout) (correct : Correct f R M) (n : ℕ) (x : Bits (a n)) (fit : R.Fits (b n) q)
    (W : List (PhysicalStep q)) :
    runBlock .chronological layout (v n) (circuit M (v n+1) (header (a := a) n x) W) =
      ((UniformInverter.born W).map (R.read (b n) q)).map (Option.map (f n x)) := by
  let h := n+1+a n
  let m := h+q
  let o := v n+1
  let w := work M m
  let head := header (a := a) n x
  let e := source h q w o
  let F := fun y : Bits q => frame w (Fin.append head y) (fun _ : Fin o => false)
  let i := fun y : Bits q => (⟨n,x,q,fit,y⟩ : SamplerOutputTask.Case a b R)
  let G := fun y : Bits q => frame w (Fin.append head y) (answer f (i y))
  have fi : ∀ y, F y ∘ e = y := fun y => SamplerOutputFrame.inside head _ y
  have fo : ∀ y z j, j ∉ Set.range e → F y j = F z j :=
    fun y z => SamplerOutputFrame.outside head _ y z
  have gi : ∀ y, G y ∘ e = y := fun y => SamplerOutputFrame.inside head _ y
  have transform := SamplerOutputBorn.law e F G fi fo gi W (processor M m o)
    (fun y z => SamplerOutputFrame.action M (Fin.append head y) (answer f (i y)) (correct (i y)) z)
  have fits : layout.Fits (v n) (circuit M o head W).qubits := SamplerOutputFrame.fitted
  rw [runBlock,ite_eq_left fits]
  simp only [circuit,blockWord,List.append_nil]
  change (UniformInverter.born
    (prepare (F (fun _ => false)) ++ (rename e W ++ processor M m o))).map (layout.read (v n) _) = _
  rw [transform,PMF.map_comp,PMF.map_comp]
  apply congrArg (fun g => (UniformInverter.born W).map g)
  funext j
  obtain ⟨y,rfl⟩ := (basis q).surjective j
  simp only [Function.comp_apply,CircuitWiringInsert.insert_basis]
  rw [R.read_basis fit]
  change layout.read (v n) (size m w (v n+1)) (basis _ (frame w (Fin.append head y)
    (Fin.cons (y ⟨R.flag,fit.1⟩) (f n x (payload (b := b) (n := n) fit y))))) = _
  rw [SamplerOutputFrame.read]
  cases y ⟨R.flag,fit.1⟩ <;> rfl

end
end OwfCommit.SamplerOutputLaw
