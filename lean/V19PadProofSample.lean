import V19PadProofEmit
import V19PadProofInput

/-! Realize the independent uniform sample used to bound point masses of any one-way family. -/
namespace OwfCommit.V19PadProofSample

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram Code original append_cells)
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19UniformInverter (backend inputWord QuantumCode ClassicalCode)
open V19PooledInverterSynthesis (Polynomial)
open V19PadProofInput
open TwoPhaseCommitment (splitTape)
open scoped ENNReal
open V19PadProofBasis (layout block tagged read)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ}

theorem generated (hd : Polynomial d) :
    ∃ Q : QuantumCode (fun n => d n + n), ∀ n (v : Bits (d n)) (t : Bits n),
      Q.execute n (V19FairTapeMachine.append v t) = PMF.pure (some t) := by
  let w := fun n => d n + n
  have hw : Polynomial w := Poly.add (show Poly id d from hd) (self id)
  obtain ⟨input,N,V⟩ := inputs hw
  let tape := fun x : Input w => ((splitTape (d x.1) x.1) x.2).2
  have T := (pieces (a := fun x : Input w => d x.1) (b := sec) (v := fun x => x.2) input N V).2
  have B := V19PadProofEmit.marked (x := tape) input T
  obtain ⟨M,exec⟩ := machine B (fits_of_computes B input)
  let Q : QuantumCode w := ⟨M,layout,.chronological,hw⟩
  refine ⟨Q,fun n v t => ?_⟩
  let x : Input w := ⟨n,V19FairTapeMachine.append v t⟩
  have eq : tape x = t := by simp only [tape,x,split_append]
  obtain ⟨o,run,out⟩ := exec x
  rw [eq] at out
  have parsed : Q.parsed n x.2 = some (block (tagged t)) :=
    Q.parsed_of_output n x.2 run (by rw [out,V19GateStream.decode_encode])
  change Q.execute n x.2 = _
  rw [QuantumCode.execute,parsed]
  exact read t

def independent (d : ℕ → ℕ) : InverterLaw d := fun n _ =>
  (PMF.uniformOfFintype (Bits n)).bind fun x => PMF.pure (some x)

theorem available (hd : Polynomial d) : ∃ A : Code backend d, A.run = independent d := by
  obtain ⟨Q,h⟩ := generated hd
  refine ⟨.fair hd (self id) WidthCode.unary (.call Q),?_⟩
  funext n y
  rw [Code.run_fair]
  apply congrArg (PMF.bind (PMF.uniformOfFintype (Bits n)))
  funext t
  exact h n y t

end

end OwfCommit.V19PadProofSample
