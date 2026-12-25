import V19RoutineProofClocked

/-! Read out a total clocked evaluation. Timeout, successful empty output and the exact instruction count are distinguished. -/
namespace OwfCommit.V19RoutineProofTotal

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofVector (eqWord finite_select)
open V19UniformWordMachine V19ReversibleTransducerSemantics
open V19CircuitProofPacket (cat)
open V19RoutineProofArray (array)
open V19RoutineProofSnapshot
open V19RoutineProofClocked (atTime)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def report : Option Result → Word
  | none => []
  | some a => pack a.steps a.output

def output (v : Option Result) := (v.map Result.output).getD []

variable {P : Program} {X : Type} {r a : X → ℕ} {u v : X → Word} {S : X → Snapshot P}

theorem finish (input : Fits r (fun x => dump (S x))) :
    let u := fun x => dump (S x)
    Computes r u (fun x => report (S x).result) ∧
    Computes r u (fun x => output (S x).result) ∧
    Computes r u (fun x => [(S x).result.isSome]) := by
  obtain ⟨pc,time,rev,_⟩ := components input
  have body := rev.seq (V19RoutineProofLength.reverse (fits_of_computes rev input))
  have full := V19RoutineProofPair.mk input time body
  have nil := literal input []
  have zero := number input (tag P none)
  refine ⟨(eqWord input pc zero full nil).output ?_,(eqWord input pc zero body nil).output ?_,
    (eqWord input pc zero (literal input [true]) (literal input [false])).output ?_⟩
  all_goals
    intro x
    cases e : (S x).label <;> simp [Snapshot.result,e,report,output,(tag_inj P).eq_iff,pair]

theorem simulate (input : Fits r u) (P : Program) (V : Computes r u v)
    (A : Computes r u (digits a)) :
    Computes r u (fun x => report (P.run (a x) (v x))) ∧
    Computes r u (fun x => output (P.run (a x) (v x))) ∧
    Computes r u (fun x => [(P.run (a x) (v x)).isSome]) := by
  have sim := V19RoutineProofClocked.run input P V A
  obtain ⟨all,res,ok⟩ := finish (fits_of_computes sim input)
  have eq (x : X) : (atTime P (v x) (a x)).result = P.run (a x) (v x) :=
    Snapshot.result_run ..
  exact ⟨(sim.seq all).output fun x => congrArg report (eq x),
    (sim.seq res).output fun x => congrArg output (eq x),
    (sim.seq ok).output fun x => congrArg (fun y => [y.isSome]) (eq x)⟩

theorem machine (input : Fits r u) (M : Machine) (V : Computes r u v)
    (A : Computes r u (digits a)) :
    Computes r u (fun x => report (M.run (a x) (v x))) ∧
    Computes r u (fun x => output (M.run (a x) (v x))) ∧
    Computes r u (fun x => [(M.run (a x) (v x)).isSome]) :=
  simulate input M.program V (V19RoutineProofMul.fuel input A M.coefficient M.degree)

end OwfCommit.V19RoutineProofTotal
