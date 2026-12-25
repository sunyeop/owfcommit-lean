import V19ResponderProofMachine
import V19ResponderProofChecked
import V19EndLiftProofInstalled

/-! Local laws on reachable rows imply the complete measured responder law. -/
namespace OwfCommit.V19ResponderProofCertified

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
open V19ResponderProofMachine (span machine)
open V19RecordProofRestricted (ready seed)
open V19ResponderProofChecked (Faithful)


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


def faithful (x : Domain I N) : Faithful (machine U B x) where
  operation c := ready I f (size x) ((normalAt) x) a.orientation a.bindingExponent P A
    (D x) (U.j x) (U.g x) (B x).gates (U.machines x) c (U.operational x c)
  seed c := seed I f (size x) ((normalAt) x) a.orientation a.bindingExponent P A
    (D x) (U.j x) (U.g x) (B x).gates (U.machines x) c (U.operational x c)
  read c j tape y entry t ctrl :=
    V19EndLiftProof.installed (G x) (D x) (slice (embedding I f a large x (U.j x) (U.g x)))
      ((P).rounds (size x)) (copy I f (size x) c j) (0 : Fin (V19UniformSender.memory A (size x)))
      ⟨0,OwfCommit.V19TrialDilation.memory_positive (Q x).circuit⟩ tape y entry t ctrl _
      (V19EndProofExtended.final hf C W A (size x) (copy I f (size x) c j) tape y entry t ctrl
        a.orientation ((pos) x) 0 (U.j x) (U.g x) (k := U.k x) (B x).one (B x).width)

end
end OwfCommit.V19ResponderProofCertified

