import V19ResponderProofMachine
import V19TargetProofSelect
import V19RecordProofPaddedClock
import V19RecordProofPaddedLimits
import V19RecordProofControl

/-! Uniform register widths, periods and terminal postprocessing for the concrete sender. -/
namespace OwfCommit.V19ResponderProofPhysical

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
open V19ResponderProofMachine (machine span)
open V19ResponderProofPath (Readout)
open V19ResponderProofController (Controller)
open V19RecordProofUniform (Reads)
open V19RecordProofDriver (driver)
open V19RoutineProofJoin (number plus)
open V19RoutineProofMul (times)
open V19RoutineProofRelease (literal)
open V19RoutineProofSum (numEq)
open V19ResponderProofAllowance (Enough)
open V19ResponderProofData (Serves)
open V19PooledInverterInstrument (Repetition)
open V19ResponderProofResolve (input)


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
local notation "precAt" => precision (d := d) I q a
local notation "normalAt" => fun x : Domain I N => normal I f (size x) (large.trans x.property)
local notation "pos" => fun x : Domain I N => OwfCommit.V19PublicModel.positive I f ((normalAt) x)


include C W in
theorem slots : Num size message (fun x : Domain I N => (Q x).W) := by
  obtain ⟨fit,N₀,_⟩ := input C N
  exact numEq (V19TargetProofSchedule.slots f C W a.bindingExponent fit N₀)
    (fun x => (V19TargetProofRequest.power I f interpreter (native I f) q a
      (size x) (large.trans x.property)).symm)

include C in
theorem memoryCode : Num size message (span U) := by
  obtain ⟨fit,N₀,_⟩ := input C N
  have dim := (V19SendProofUniform.sizes A fit N₀).1
  exact plus fit (plus fit (plus fit dim U.left) (number fit 2)) (plus fit U.right (number fit 2))

theorem period : Num size message (fun x => V19ResponderProofEngine.period (machine U B x)) := by
  obtain ⟨fit,_,_⟩ := input C N
  have count := slots (C := C) (W := W) (q := q) (a := a) (large := large)
  have one := number fit 1
  have post := plus fit one (plus fit (times fit count (plus fit U.estimate U.repair)) U.estimate)
  exact plus fit (plus fit U.pre one) post

variable {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (p : Y → Domain I N) (c : ∀ y, Component I f (size (p y)))
    (j : ∀ y, Repetition I f (size (p y)))
    (G₀ : Access size message s v p)
    (C₀ : Num s v (fun y => (c y).val)) (J₀ : Num s v (fun y => (j y).val))

include G₀ C₀ J₀ in
theorem readout :
    Readout s v I f (fun y => size (p y)) (fun _ => 6) (fun _ => id)
      (D := fun y => (Q (p y)).circuit)
      (fun y => (machine U B (p y)).terminal (c y) (j y)) := by
  have N₀ := G₀.get (input C N).2.1
  have copyCode := V19TargetProofSelect.component f C W (c := c) (j := j) G₀.fit N₀ C₀ J₀
  constructor
  intro Z z w l tape x entry t ctrl G₁ T X E H L
  exact V19EndProofExtended.serves hf C W A
    (fun i => copy I f (size (p (l i))) (c (l i)) (j (l i)))
    tape x entry t ctrl (fun _ => a.orientation) (fun i => (pos) (p (l i)))
    (fun _ => 0) (fun i => U.j (p (l i))) (fun i => U.g (p (l i))) G₁.fit
    (G₁.get N₀) (G₁.get copyCode) T X E H L (literal G₁.fit [a.orientation])
    (G₁.get (G₀.get U.width)) (G₁.get (G₀.get U.left)) (G₁.get (G₀.get U.right))

end
end OwfCommit.V19ResponderProofPhysical

