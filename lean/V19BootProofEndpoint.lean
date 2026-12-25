import V19BootProofRead
import V19BootProofLaw
import V19BootProofMachine
import V19BridgeProofAvailable

/-! A uniformly generated first call from the actual directed reduction,
verifier and graph prover. Agreement is exact at every input length. -/
namespace OwfCommit.V19BootProofEndpoint

open ArgumentReduction
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformDirectedCompiler (Compiler)
open V19SharedOpeningProgram (Program)
open V19UniformSender (width)
open V19UniformWordMachine (Machine)
open V19BootProofPanel (setup)
open V19BootProofMachine (shape plans encodeHeader sizes)
open V19BootProofSend (first first_run)
open V19BridgeProofCode (Boot)
open V19BridgeProofJobs (WritesBoot)
open V19BridgeProofAvailable (Begins)
open V19BootProofLaw (boot)
open V19CoherentProofStage (ComputesPlan)
open Filter
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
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
  · exact V19BridgeProofZero.source ok.fit ok.width
  · exact V19BootProofStream.encode B M ok.fit ok.width ok.slot ok.steps ok.coins H
  · obtain ⟨F,N,T⟩ := V19BootProofRead.parse B M ok.width ok.slot ok.steps ok.coins H
    exact (V19BootProofLaunch.compile hf C W A front F N T).value

theorem exact_run (M : Machine) (ok : ∀ i, ComputesPlan (B i) M (Q i)) (n : ℕ) :
    (program (I := I) (f := f) front A M n).run =
      let ref := V19OpeningMachineSender.circuit A n red I.wire f
      (ref.send 0 [] []).run ref.initial := by
  have fit := V19BootProofAllocation.fits red A (V19PublicTheorem.protocol I.wire f) n
  have valid := V19BootProofSend.valid red A _ n _ fit
  exact (V19BootProofLaw.run (B n) M (zero := rfl) (A := script n) (works := ok n) valid).trans
    (first_run red A n I.wire f)

include hf C W in
theorem begins : Begins red I.wire f A := by
  obtain ⟨M,ok⟩ := V19BootProofMachine.machine hf C W A front
  exact ⟨program (I := I) (f := f) front A M,uniform hf C W front A M,
    Eventually.of_forall (exact_run (I := I) (f := f) front A M ok)⟩

end
end OwfCommit.V19BootProofEndpoint
