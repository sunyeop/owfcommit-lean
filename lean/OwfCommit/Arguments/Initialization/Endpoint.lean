import OwfCommit.Arguments.Initialization.Read
import OwfCommit.Arguments.Initialization.Law
import OwfCommit.Arguments.Initialization.Machine
import OwfCommit.Arguments.Implementation.Available

/-! A uniformly generated first call from the actual directed reduction,
verifier and graph prover. Agreement is exact at every input length. -/
namespace OwfCommit.ProverInitializationEndpoint

open ArgumentReduction
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open UniformDirectedCompiler (Compiler)
open SharedOpeningProgram (Program)
open SenderMachine (width)
open UniformWordMachine (Machine)
open ProverInitializationPanel (setup)
open ProverInitializationMachine (shape plans encodeHeader sizes)
open ProverInitializationSend (first first_run)
open ArgumentImplementationCode (Boot)
open ArgumentImplementationJobs (WritesBoot)
open ArgumentImplementationAvailable (Begins)
open ProverInitializationLaw (boot)
open CoherentSimulationStage (ComputesPlan)
open Filter
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (front : Compiler R) (A : Program R)

local notation "red" => front.toBinary.toReduction
local notation "S" => shape A front I.wire f
local notation "Q" => plans A front I.wire f
local notation "script" => fun i => first red A i I.wire f
local notation "B" => setup S

def program (M : Machine) (i : ℕ) : Boot (width A.toHardware i) :=
  boot (B i) M (script i)

include hf C W in
theorem uniform (M : Machine) :
    WritesBoot id (program (I := I) (f := f) front A M) := by
  have ok := sizes (f := f) C W A front
  have H := encodeHeader ok
  constructor
  · exact ArgumentImplementationZero.source ok.fit ok.width
  · exact ProverInitializationStream.encode B M ok.fit ok.width ok.slot ok.steps ok.coins H
  · obtain ⟨F,N,T⟩ := ProverInitializationRead.parse B M ok.width ok.slot ok.steps ok.coins H
    exact (ProverInitializationLaunch.compile hf C W A front F N T).value

theorem exact_run (M : Machine) (ok : ∀ i, ComputesPlan (B i) M (Q i)) (n : ℕ) :
    (program (I := I) (f := f) front A M n).run =
      let ref := OpeningMachineSender.circuit A n red I.wire f
      (ref.send 0 [] []).run ref.initial := by
  have fit := ProverInitializationAllocation.fits red A (PublicTheorem.protocol I.wire f) n
  have valid := ProverInitializationSend.valid red A _ n _ fit
  exact (ProverInitializationLaw.run (B n) M (zero := rfl) (A := script n) (works := ok n) valid).trans
    (first_run red A n I.wire f)

include hf C W in
theorem begins : Begins red I.wire f A := by
  obtain ⟨M,ok⟩ := ProverInitializationMachine.machine hf C W A front
  exact ⟨program (I := I) (f := f) front A M,uniform hf C W front A M,
    Eventually.of_forall (exact_run (I := I) (f := f) front A M ok)⟩

end
end OwfCommit.ProverInitializationEndpoint
