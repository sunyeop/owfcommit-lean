import V19ResponderProofPhysical

/-! Construct the uniform controller from the installed source and repair operations. -/
namespace OwfCommit.V19ResponderProofPhysicalController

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
open V19ResponderProofPhysical (slots memoryCode period readout)
open V19RecordProofPadded (pieces ordinary)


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


variable {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (p : Y → Domain I N) (c : ∀ y, Component I f (size (p y)))
    (j : ∀ y, Repetition I f (size (p y)))
    (G₀ : Access size message s v p)
    (C₀ : Num s v (fun y => (c y).val)) (J₀ : Num s v (fun y => (j y).val))



include G₀ C₀ in
theorem controller :
    Controller s v I f (fun y => size (p y)) (fun y => (Q (p y)).W)
      (D := fun y => (Q (p y)).circuit) (fun _ => id)
      (fun y => driver (Q (p y)) (c y) (machine U B (p y)).operations) := by
  have N₀ := G₀.get (input C N).2.1
  have count := G₀.get (slots (C := C) (W := W) (q := q) (a := a) (large := large))
  have dim := (V19SendProofUniform.sizes A G₀.fit N₀).1
  have K := G₀.get U.width
  have F₀ := (V19HashProofEval.widths C G₀.fit N₀).2.1
  have left := G₀.get U.left
  have right := G₀.get U.right
  have L := G₀.get U.estimate
  have Z := G₀.get U.repair
  let V := fun y => pieces I f (size (p y)) ((normalAt) (p y)) a.orientation
    a.bindingExponent P A (precAt (p y)) (U.j (p y)) (U.g (p y))
    (B (p y)).gates (U.machines (p y))
  have gauges := U.gauges p c G₀ C₀
    (fun y => ordinary (size (p y)) A (U.j (p y)) (U.g (p y)) (B (p y)).gates)
  have active := V19RecordProofGauges.reads (fun y => G (p y)) c V
    (fun _ => id) (G₀.get (memoryCode (C := C) U)) K F₀ count L Z gauges
  refine ⟨G₀.fit,N₀,count,?_,literal G₀.fit [],?_⟩
  · exact V19RecordProofPadded.clock (I := I) (f := f)
      (n := fun y => size (p y)) (k := fun y => U.k (p y))
      (h := fun y => (normalAt) (p y)) (sign := fun _ => a.orientation)
      (j := fun y => U.j (p y)) (g := fun y => U.g (p y))
      (a := fun _ => a.bindingExponent) (b := fun y => precAt (p y))
      (s := fun y => U.s (p y)) (l := fun y => U.l (p y)) (z := fun y => U.z (p y))
      P A (fun y => (B (p y)).gates) c (fun y => U.machines (p y))
      C W G₀.fit N₀ C₀ K dim left right (G₀.get U.pre) L Z count active
  · exact V19RecordProofPadded.limits (I := I) (f := f)
      (n := fun y => size (p y)) (k := fun y => U.k (p y))
      (h := fun y => (normalAt) (p y)) (sign := fun _ => a.orientation)
      (j := fun y => U.j (p y)) (g := fun y => U.g (p y))
      (a := fun _ => a.bindingExponent) (b := fun y => precAt (p y))
      (s := fun y => U.s (p y)) (l := fun y => U.l (p y)) (z := fun y => U.z (p y))
      P A (fun y => (B (p y)).gates) c (fun y => U.machines (p y))
      hf C W G₀.fit N₀ count

theorem uniform : Uniform size message (fun _ => id) (machine U B) := by
  obtain ⟨fit,N₀,_⟩ := input C N
  have dim := (V19SendProofUniform.sizes A fit N₀).1
  refine ⟨fit,N₀,memoryCode (C := C) U,U.width,number fit 1,period U B,
    number fit 1,number fit 6,V19RecordProofPadded.initial (k := U.k) A fit N₀ dim U.left U.right,?_⟩
  intro Y s v p c j G₀ C₀ J₀
  exact ⟨controller U B p c G₀ C₀,readout U B p c j G₀ C₀ J₀⟩

end
end OwfCommit.V19ResponderProofPhysicalController

