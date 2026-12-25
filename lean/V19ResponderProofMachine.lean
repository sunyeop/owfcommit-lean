import V19ResponderProofResolve
import V19ResponderProofAllowance
import V19ResponderProofPlacement
import V19EndProofExtended

/-! The measured responder operates on one padded sender register and has a bounded terminal readout. -/
namespace OwfCommit.V19ResponderProofMachine

open V19PublicKey (Index)
open V19ResponderProofFlow (Case size message)
open V19ResponderProofTrial (supplied)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19TargetProofSchedule (Num)
open V19TargetProofRequest (cutoff normal)
open V19RecordProofConcrete (parameters)
open V19RecordProofNative (Routines Operational Pieces)
open V19RecordProofGauges (Gauges)
open V19ResponderProofData (Access)
open V19PooledInverterInstrument (Component)
open V19StackProofCode (Word)
open V19GaugeProof (Run)
open V19PublicTheorem (protocol)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule
open V19ResponderProofEngine (Engine)
open V19ResponderProofUniform (Uniform)
open V19ResponderProofBounded (BoundedEngine)
open V19ResponderProofRoutines (Domain)
open V19TargetProofRequest (Realization recorder)
open V19ResponderProofTrial (assign)
open V19ResponderProofWidth (suppliedCode)
open V19IndexedWireHash (Code)
open V19PadProofNormalize (Secure)
open V19FairTapeMachine (WidthCode)
open V19RoutineProofCalc (Computes Fits)
open V19PadProofInput (inputs)
open V19HonestProofWidth (polynomial)
open V19EndProofDilation (native)
open V19ResponderProofRoutines (source precision memory embedding)
open V19ResponderProofPlacement (Installation)
open V19ResponderProofResolve (device)
open V19ResponderProofAllowance (Enough)
open V19ResponderProofDriver (Record)
open V19ResponderProofEngine (copy)
open V19RecordProofNative (slice)
open V19RecordProofPadded (operations setup)
open V19ResponderProofDispatch (codec)
open V19ResponderProofSafe (Safe)
open V19BranchExecution (answerAt)
open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19TrialDilation.memory_positive from V19TrialDilation

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    {I : Index F} {f : FunctionFamily d} {hf : Secure f} {C : Code I} {W : WidthCode d}
    {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}
    {floor : Domain I N → ℕ} (U : Installation I f q a large floor)
    (B : ∀ x, Enough hf C W a.sender (size x) (device I f q a large x).W (U.k x))

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
local notation "P" => protocol I.wire f
local notation "A" => a.sender
local notation "G" => source I f a large
local notation "Q" => device I f q a large
local notation "D" => precision (d := d) I q a
local notation "normalAt" => fun x : Domain I N => normal I f (size x) (large.trans x.property)
local notation "pos" => fun x : Domain I N => OwfCommit.V19PublicModel.positive I f ((normalAt) x)

abbrev span (x : Domain I N) := memory I a x (U.j x) (U.g x)

def machine (x : Domain I N) : Engine (Q x) (span U x) (U.k x) where
  setup := setup (size x) A (U.j x) (U.g x) (U.k x)
  start := 1
  operations := operations I f (size x) ((normalAt) x) a.orientation a.bindingExponent P A
    (D x) (U.j x) (U.g x) (B x).gates (U.machines x)
  terminal c j tape y entry t ctrl :=
    V19EndProofExtended.plan hf C W A (size x) (copy I f (size x) c j) tape y entry t ctrl
      a.orientation ((pos) x) 0 (U.j x) (U.g x) (U.k x)
  finish := 6

theorem safe (x : Domain I N) (c : Component I f (size x)) {b : ℕ}
    (H : V19ResponderProofCost.Budget I f A (size x) (Q x).W b) :
    Safe (V19RecordProofDriver.driver (Q x) c (machine U B x).operations)
      (codec I f (size x) (Q x).W (Q x).circuit id) S R (size x) b := by
  let V := V19RecordProofPadded.pieces I f (size x) ((normalAt) x) a.orientation
    a.bindingExponent P A (D x) (U.j x) (U.g x) (B x).gates (U.machines x)
  constructor
  · refine ⟨H.traffic,fun m => (V19RecordProofCodec.encode_length m).le.trans H.table,
      Nat.zero_le _,?_⟩
    intro t tr ctrl h e eq
    have L := V19FlowProofExtend.output (U.j x) (U.g x)
      (V19SendProofPlan.send A (size x) (U.k x) t tr ctrl)
    exact (V19SendProofPlan.lengths A (size x) (U.k x) P t tr ctrl h
      (m := e.1) (next := e.2) ((congrFun L h).symm.trans eq)).2.trans H.observer
  · intro t _ y _
    exact V19RecordProofNative.capture_bound (G x) (D x) V c t y.1 y.2.1 y.2.2
  · intro t _ y _
    exact (V.ordinary t y.1 y.2.1).bound
  · intro t _ y _ _ e _
    exact V19RecordProofNative.post_bound (G x) (D x) V c t y.1 e.1 e.2.1 e.2.2

theorem bounded (x : Domain I N) : BoundedEngine (machine U B x) := by
  constructor
  · exact V19RecordProofPadded.setup_bound (size x) A (U.j x) (U.g x) (B x).gates
  · intro c
    obtain ⟨b,H,L⟩ := (B x).final
    refine ⟨_,b,safe U B x c H,?_⟩
    intro j tape y entry z valid
    obtain ⟨T,J,K⟩ := valid z rfl
    let last : V19ResponderProofCost.Last I f (size x) b :=
      ⟨copy I f (size x) c j,tape,y,entry,z.1,z.2.1,a.orientation,((pos) x),T,J,K⟩
    exact V19EndProofExtended.bounded hf C W A (size x) (copy I f (size x) c j)
      tape y entry z.1 z.2.1 a.orientation ((pos) x) 0 (U.j x) (U.g x) (L last)



end
end OwfCommit.V19ResponderProofMachine

