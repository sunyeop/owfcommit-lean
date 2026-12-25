import V19PadProofInput

/-! Close the original uniform quantum machine model under classical preprocessing. All nested fair suffixes are preserved, including on timeout. -/
namespace OwfCommit.V19PadProofCompose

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d e w : ℕ → ℕ} {F : Transform d e}

def keep (F : Transform d e) (w : ℕ → ℕ) :
    Transform (fun n => d n + w n) (fun n => e n + w n) :=
  fun n v => let a := splitTape (d n) (w n) v
             V19FairTapeMachine.append (F n a.1) a.2

theorem suffix (A : Uniform F) (W : WidthCode w) : Uniform (keep F w) := by
  intro X r n u y input N V
  have T := V19RoutineProofWidth.invoke W input N
  obtain ⟨L,R⟩ := pieces (a := fun x => d (n x)) (v := y) input T V
  have dst := A (y := fun x => (splitTape (d (n x)) (w (n x)) (y x)).1) input N L
  apply (cat input dst R).output
  intro x
  rw [keep]
  exact (append_cells ..).symm

theorem call (hd : Polynomial d) (A : Uniform F) (Q : QuantumCode e) :
    ∃ R : QuantumCode d, ∀ n v, R.execute n v = Q.execute n (F n v) := by
  obtain ⟨input,N,V⟩ := inputs hd
  have B := A (y := fun x : Input d => x.2) input N V
  have S := (V19RoutineProofTotal.machine input Q.machine (packet input N B) N).2.1
  obtain ⟨M,exec⟩ := machine S (fits_of_computes S input)
  let R : QuantumCode d := ⟨M,Q.layout,Q.mode,hd⟩
  refine ⟨R,fun n v => ?_⟩
  obtain ⟨a,ok,res⟩ := exec ⟨n,v⟩
  have parse : R.parsed n v = Q.parsed n (F n v) := by
    change R.machine.run n (inputWord n v) = some a at ok
    change a.output = V19RoutineProofTotal.output (Q.machine.run n (inputWord n (F n v))) at res
    rw [QuantumCode.parsed,ok,QuantumCode.parsed]
    simp only [Option.bind_some,res]
    cases Q.machine.run n (inputWord n (F n v)) <;> rfl
  rw [QuantumCode.execute,parse,QuantumCode.execute]

theorem liftCode (hd : Polynomial d) (A : Uniform F) (P : Code backend e) :
    ∃ R : Code backend d, ∀ n v, R.run n v = P.run n (F n v) := by
  induction P generalizing d with
  | call Q =>
    obtain ⟨R,h⟩ := call hd A Q
    exact ⟨.call R,h⟩
  | fair _ hw W P ih =>
    have h := Poly.add (show Poly id d from hd) (show Poly id _ from hw)
    obtain ⟨R,ok⟩ := ih h (suffix A W)
    refine ⟨.fair hd hw W R,fun n v => ?_⟩
    rw [Code.run_fair,Code.run_fair]
    apply congrArg (PMF.bind _)
    funext t
    rw [ok,keep,split_append]

end

end OwfCommit.V19PadProofCompose
