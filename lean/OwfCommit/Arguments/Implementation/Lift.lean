import OwfCommit.Arguments.Implementation.Block
import OwfCommit.Arguments.Implementation.Live
import OwfCommit.Arguments.Implementation.Emission

/-! Run the emitted gates as the sender actually reads them. Every later commit transition equals the graph sender transition with the extra register at zero. -/
namespace OwfCommit.ArgumentImplementationLift

open ClassicalInteraction NativeSenderOpening
open StackProgramCode (Word)
open NPRowCodec (encodeNat encodeTranscript)
open SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open SharedOpening (report observe decodeReport)
open SenderMachine (memory width initialized initializeSource)
open ArgumentImplementationFields ArgumentImplementationQuery
open OpeningLiveSend (graphQuery encode)
open WordAlgorithmTotal (output)
open ArgumentImplementationObserve (request native op answer)
open ArgumentImplementationDispatch (Outside)
open ArgumentImplementationInstall (Installed Call Readback)
open GateOpening (Read Send inputBlank)
open FiniteGateSet (gates)
open SenderMachine (Query)
open SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section
open ArgumentImplementationPhysical (select action record response)
open SharedOpeningProgram (Program uniformFamily)
open ArgumentReduction (Relation)
open ArgumentImplementationEmission (Compiled reserve)
open ArgumentImplementationPad (widen block extend)
open ArgumentImplementationLive (external)
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

variable {H B U : Hardware} {L : ℕ → ℕ} (I : Compiled H L B U)

include I in
theorem loaded (n j : ℕ) (t : Transcript) (f : Saved)
    (fit : (request H n (j+1) t f).length ≤ L n) :
    select U n (2^(width H n+reserve H B n)) (external H n j t f) =
      (widen (op H n t f).1 (reserve H B n),true::request H n (j+1) t f) := by
  let k := reserve H B n
  let W := (op H n t f).1
  have writes : output (U.gates.run n (external H n j t f).encode) =
      GateStream.encode (block W k) := I.live ⟨n,j,t,f,fit⟩
  have same : adaptive U n (2^(width H n+k)) (external H n j t f).encode = some (widen W k) :=
    ArgumentImplementationBlock.admitted (U := U) (n := n) (v := (external H n j t f).encode)
      (width H n+k) W.env (block W k).forward writes
  rw [select,same]
  rfl

include I in
theorem measure (n j : ℕ) (t : Transcript) (f : Saved)
    (fit : (request H n (j+1) t f).length ≤ L n) :
    action U n (select U n (2^(width H n+reserve H B n)) (external H n j t f)) =
      (widen (op H n t f).1 (reserve H B n)).record
        (fun i => decodeReport (answer H n t f i)) := by
  rw [record,loaded I n j t f fit]
  apply congrArg ((widen (op H n t f).1 (reserve H B n)).record (C := Word))
  funext i
  exact congrArg decodeReport (I.observeLive ⟨⟨n,j,t,f,fit⟩,i⟩)

open private OwfCommit.OpeningMachineSender.call
  OwfCommit.OpeningMachineSender.pack_live from OwfCommit.Opening.OpeningMachineSender

variable {R : Relation} (A : Program R) (n j : ℕ) (t : Transcript) (f : Saved)
local notation "d" => memory A.toHardware n
local notation "p" => width A.toHardware n
local notation "k" => reserve A.toHardware B n
local notation "padded" => extend p k

theorem run (compiled : Compiled A.toHardware L B U)
    (fit : (request A.toHardware n (j+1) t f).length ≤ L n)
    (boot : HeavyParentInstrument.Program (Option Saved) d) (ρ : State d) :
    (action U n (select U n (2^(p+k)) (external A.toHardware n j t f))).run (padded ρ) =
      ((OpeningMachineSender.send A n d boot (j+1) t (encode n d f)).run ρ).map
        (Option.map fun (m,c,σ) => (m,c,padded σ)) := by
  have ne : encode n d f ≠ [] := OwfCommit.OpeningMachineSender.pack_live n d f
  rw [measure compiled n j t f fit,ArgumentImplementationPad.run_exact _ _ (ArgumentImplementationBlock.blank A.toHardware n t f),
    ArgumentImplementationLive.graph A n j t f,OpeningLiveObserver.measured_run,
    OpeningMachineSender.send,ite_eq_right ne,OwfCommit.OpeningMachineSender.call,
    OpeningMachineFrame.sendBytes_eq,OpeningMachine.dispatch_run,OpeningMachine.run_eq]

end
end OwfCommit.ArgumentImplementationLift
