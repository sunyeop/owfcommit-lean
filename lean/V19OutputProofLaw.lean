import V19OutputProofBorn
import V19OutputProofFrame
import V19OutputProofTask
import V19LengthProofRead

/-! The original gates act on the end of the framed input. The output
processor subsequently writes the new readout flag and payload in front. -/
namespace OwfCommit.V19OutputProofLaw
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19UniformInverter (backend inputWord QuantumCode Readout PhysicalStep)
open V19PadProofInput (Uniform wire_eq)
open TwoPhaseCommitment (splitTape)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open V19OutputProofFrame (size frame source processor work)
open V19OutputProofBorn (prepare)
open V19OutputProofTask (header payload Correct answer)
open V19FiniteGateSet (basis)
open V19UniformInverter (runBlock blockWord)
open V19WireProof (rename)
open V19PadProofBasis (layout)
open V19GateStream (Block)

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
      ((V19UniformInverter.born W).map (R.read (b n) q)).map (Option.map (f n x)) := by
  let h := n+1+a n
  let m := h+q
  let o := v n+1
  let w := work M m
  let head := header (a := a) n x
  let e := source h q w o
  let F := fun y : Bits q => frame w (Fin.append head y) (fun _ : Fin o => false)
  let i := fun y : Bits q => (⟨n,x,q,fit,y⟩ : V19OutputProofTask.Case a b R)
  let G := fun y : Bits q => frame w (Fin.append head y) (answer f (i y))
  have fi : ∀ y, F y ∘ e = y := fun y => V19OutputProofFrame.inside head _ y
  have fo : ∀ y z j, j ∉ Set.range e → F y j = F z j :=
    fun y z => V19OutputProofFrame.outside head _ y z
  have gi : ∀ y, G y ∘ e = y := fun y => V19OutputProofFrame.inside head _ y
  have transform := V19OutputProofBorn.law e F G fi fo gi W (processor M m o)
    (fun y z => V19OutputProofFrame.action M (Fin.append head y) (answer f (i y)) (correct (i y)) z)
  have fits : layout.Fits (v n) (circuit M o head W).qubits := V19OutputProofFrame.fitted
  rw [runBlock,ite_eq_left fits]
  simp only [circuit,blockWord,List.append_nil]
  change (V19UniformInverter.born
    (prepare (F (fun _ => false)) ++ (rename e W ++ processor M m o))).map (layout.read (v n) _) = _
  rw [transform,PMF.map_comp,PMF.map_comp]
  apply congrArg (fun g => (V19UniformInverter.born W).map g)
  funext j
  obtain ⟨y,rfl⟩ := (basis q).surjective j
  simp only [Function.comp_apply,V19WireProofInsert.insert_basis]
  rw [R.read_basis fit]
  change layout.read (v n) (size m w (v n+1)) (basis _ (frame w (Fin.append head y)
    (Fin.cons (y ⟨R.flag,fit.1⟩) (f n x (payload (b := b) (n := n) fit y))))) = _
  rw [V19OutputProofFrame.read]
  cases y ⟨R.flag,fit.1⟩ <;> rfl

end
end OwfCommit.V19OutputProofLaw

