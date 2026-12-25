import V19ResponderProofPhysicalController
import V19ResponderProofCertified
import V19TargetProofMeasured
import V19ResponderProofEndpoint

/-! Allocate the common cost bound and obtain the physical fixed-input response law. -/
namespace OwfCommit.V19ResponderProofBuilt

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
open V19TargetProofRequest (recorder)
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
open V19ResponderProofPhysical (slots)
open V19ResponderProofPhysicalController (uniform)
open V19TargetProofMeasured (Realization)
open V19ResponderProofPlacement (Available)
open V19ResponderProofCertified (faithful)
open V19ResponderProofMachine (bounded)
open V19ResponderProofChecked (live)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    {I : Index F} {f : FunctionFamily d} (hf : Secure f) (C : Code I) (W : WidthCode d)
    {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}

include hf C W

theorem built {floor : Domain I N → ℕ} (U : Installation I f q a large floor)
    (B : ∀ x, Enough hf C W a.sender (size x) (device I f q a large x).W (U.k x)) :
    Nonempty (Realization I f interpreter (native I f) q a) := by
  obtain ⟨_,N₀,V⟩ := input C N
  have spec := V19ResponderProofUniform.spec (feed := assign I) (arg := fun x => x.val.2)
    (uniform U B) hf C W (V19ResponderProofCompute.challenge C) V a.bindingExponent
    (fun x => V19TargetProofRequest.power I f interpreter (native I f) q a
      (size x) (large.trans x.property)) N₀ (bounded U B)
  refine ⟨⟨N,large,span U,U.k,machine U B,?_,spec⟩⟩
  intro x b y
  exact live (machine U B x) (V19TargetProofRequest.power I f interpreter (native I f) q a
    (size x) (large.trans x.property))
    (V19TargetProofRealize.challenge (I := I) (assign I) x) (faithful U B x) b y

theorem realization (H : Available I f q a) :
    Nonempty (Realization I f interpreter (native I f) q a) := by
  obtain ⟨N,large,place⟩ := H
  obtain ⟨fit,N₀,_⟩ := input C N
  have K := slots (C := C) (W := W) (q := q) (a := a) (large := large)
  obtain ⟨floor,F₀,enough⟩ := V19ResponderProofAllowance.room hf C W a.sender fit N₀ N₀ K
  obtain ⟨U⟩ := place floor F₀
  exact built hf C W U (fun x => (enough x).mono (U.fits x))

theorem runs (H : Available I f q a) :
    V19ResponderProofMix.Runs I
      (V19UniformCollisionRegistration.compileRequest I f interpreter (native I f) q a)
      (assign I) :=
  V19TargetProofMeasured.runs I f interpreter (native I f) q a C
    (Classical.choice (realization hf C W H))

/-- The generated sampler applies uniformly to all classical keys, targets and final tests. -/
theorem samplable (H : Available I f q a) :
    V19ResponderProofLaw.Samplable
      (V19UniformCollisionBackend.index I
        (V19UniformCollisionRegistration.compileRequest I f interpreter (native I f) q)) a :=
  V19ResponderProofEndpoint.ofRuns
    (compile := V19UniformCollisionRegistration.compileRequest I f interpreter (native I f) q)
    (A := a) C (runs hf C W H)

end
end OwfCommit.V19ResponderProofBuilt

