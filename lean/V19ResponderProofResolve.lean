import V19ResponderProofRoutines
import V19ResponderProofUniform
import V19ResponderProofCompute

/-! Registration of a concrete measured policy at all normal lengths, with the supplied challenge wire. -/
namespace OwfCommit.V19ResponderProofResolve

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
open V19ResponderProofEngine (Engine Faithful)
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


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    {I : Index F} {f : FunctionFamily d} (hf : Secure f) (C : Code I) (W : WidthCode d)
    {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}

abbrev device (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N) (x : Domain I N) :=
  recorder I f interpreter (native I f) q a (size x) (large.trans x.property)

include C in
theorem input (N : ℕ) :
    Fits (@size (supplied I) N) message ∧ Num (@size (supplied I) N) message size ∧
    Computes (@size (supplied I) N) message (fun x => List.ofFn x.val.2) := by
  obtain ⟨fit,n,bits⟩ := inputs (polynomial (suppliedCode C))
  let p := fun x : Domain I N => x.val
  exact ⟨fit.restrict p,n.restrict p,bits.restrict p⟩

include hf C W

theorem realization {p k : Domain I N → ℕ}
    {E : ∀ x, Engine (device I f q a large x) (p x) (k x)}
    {g : ∀ x, (device I f q a large x).circuit.Control → Word}
    (U : Uniform size message g E)
    (H : ∀ x, Faithful (E x)) (B : ∀ x, BoundedEngine (E x)) :
    Nonempty (Realization I f interpreter (native I f) q a) := by
  obtain ⟨_,N₀,V⟩ := input C N
  have spec := V19ResponderProofUniform.spec (feed := assign I) (arg := fun x => x.val.2)
    U hf C W (V19ResponderProofCompute.challenge C) V a.bindingExponent
    (fun x => V19TargetProofRequest.power I f interpreter (native I f) q a
      (size x) (large.trans x.property)) N₀ B
  exact ⟨⟨N,large,p,k,E,H,spec⟩⟩


end
end OwfCommit.V19ResponderProofResolve

