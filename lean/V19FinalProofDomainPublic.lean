import V19FinalProofDomainAPI
import V19FinalProofDomainPack
import V19FinalProofDomainTape
import V19FinalProofTable
import V19FinalProofNumbers
import V19ResponderProofResolve
import V19TargetProofSelect

/-! Compute every public task input and its duration on the expanded domain. -/
namespace OwfCommit.V19FinalProofDomainPublic

open V19StackProofCode (Word)
open V19RoutineProofCalc
open V19RoutineProofJoin (number plus)
open V19RoutineProofMul (times)
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open V19TargetProofEnvelope (extend)
open V19RecordProofBudget (Budget)
open V19FinalProof (cover cover_budget)
open ClassicalInteraction
open V19PublicKey (Index)
open V19UniformSender (interpreter width)
open V19UniformCollisionRegistration (Request)
open V19TargetProofRequest (cutoff normal)
open V19ResponderProofRoutines (Domain source precision memory embedding)
open V19ResponderProofFlow (size message)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19ResponderProofLink (Final)
open V19FlowProofPlan (Plan Bounded)
open V19FlowProofSpec (record)
open V19MarkedDecomposition (componentCopies)
open V19SelectedSourceIH (copyStart)
open V19FinalProof (Task)
open V19TailProofCode (Point point)
open V19TailProofTape (pack)
open V19PickProofCodec (save)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19ProtectedMiss (sitesAt)
open V19FinishProof (endpoint)
open NativeIHSource (Choice)
open InteractiveHashing (PublicTranscript)
open V19FinalProofDomainAPI (Bucket Component Repetition Target Pick Tape duration Plans Ready task)
open V19FinalProofDomainPack (Input root Packed bundle)
open V19FinalProof (Public Prepared)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19TargetProofWidthsPublic (fingerprint)
open V19TargetProofSchedule (components repetitions)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19FiniteGateCompiler.precision
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter) {N : ℕ} (large : cutoff I f ≤ N)

local notation "S" => V19Grid.schedule I.wire f
local notation "G" => source I f a large
local notation "b" => precision (d := d) I q a
local notation "Q" => fun x => installed (G x) (b x)
abbrev Cases :=
  Input (fun x : Domain I N => (S).componentsPred (size x)+1)
    (fun x => (S).repetitionsPred (size x)+1)
    (fun x => pivots (size x) (d (size x))) (fun x => output (size x) 0)
    (fun x => ((Q) x).T) (fun x => sitesAt I f (size x)) (fun x => ((Q) x).padded)

abbrev base (x : Cases I f q a large) : Domain I N := x.x.x

abbrev request (x : Cases I f q a large) :=
  task I f q a large x.x.x x.x.component x.x.repetition x.x.target x.pick x.tape

abbrev rank (x : Cases I f q a large) := size x.x.x

abbrev present (z : Domain I N → ℕ) (x : Cases I f q a large) := z x.x.x

variable (C : Code I) (W : WidthCode d) {z : Domain I N → ℕ}

include C W

theorem data (Z : Num size message z) :
    Num size message (duration I f q a large) ∧
    ∃ v : Cases I f q a large → Word, Packed size message v ∧
      Public (request I f q a large) (rank I f q a large) v (present I f q a large z) := by
  obtain ⟨fit,n,_⟩ := V19ResponderProofResolve.input C N
  have R := V19FinalProof.registeredSizes I f q a (n := @size _ N)
    (h := fun x => normal I f _ (large.trans x.property)) (sign := a.orientation)
    G C W fit n
  have B : Num size message (b : Domain I N → ℕ) := (fingerprint d q a W fit n).1
  have clk : Num size message (duration I f q a large) :=
    V19FinalProof.tick_code fit R.count (plus fit
      (times fit (number fit 12) (plus fit R.pairs (number fit 1))) (number fit 7)) R.precision
  obtain ⟨v,F₀⟩ := bundle (s := fun x : Domain I N => sitesAt I f (size x)) fit n
    (components f C W fit n) (repetitions f C W fit n) R.pivots R.output R.count R.padded
  have H := F₀.base.fit
  have N' := F₀.base.get n
  refine ⟨clk,v,F₀,H,N',N',F₀.base.get B,F₀.base.get Z,F₀.component,?_,?_,F₀.pick,?_,F₀.target⟩
  · exact V19TargetProofSelect.component f C W (c := fun x : Cases I f q a large => x.x.component)
      (j := fun x => x.x.repetition) H N' F₀.component F₀.repetition
  · exact V19PickProofCodec.site (c := fun x : Cases I f q a large => x.pick) H F₀.pick
  · exact V19FinalProofDomainTape.history (fun x : Cases I f q a large => x.tape) H
      (F₀.base.get R.pivots) (F₀.base.get R.output) F₀.tape

end
end OwfCommit.V19FinalProofDomainPublic

