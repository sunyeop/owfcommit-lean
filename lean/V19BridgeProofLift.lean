import V19BridgeProofBlock
import V19BridgeProofLive
import V19BridgeProofEmission

/-! Run the emitted gates as the sender actually reads them. Every later commit transition equals the graph sender transition with the extra register at zero. -/
namespace OwfCommit.V19BridgeProofLift

open ClassicalInteraction NativeSenderOpening
open V19StackProofCode (Word)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open V19SharedOpening (report observe decodeReport)
open V19UniformSender (memory width initialized initializeSource)
open V19BridgeProofFields V19BridgeProofQuery
open V19OpeningLiveSend (graphQuery encode)
open V19RoutineProofTotal (output)
open V19BridgeProofObserve (request native op answer)
open V19BridgeProofDispatch (Outside)
open V19BridgeProofInstall (Installed Call Readback)
open V19GateOpening (Read Send inputBlank)
open V19FiniteGateSet (gates)
open V19UniformSender (Query)
open V19SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section
open V19BridgeProofPhysical (select action record response)
open V19SharedOpeningProgram (Program uniformFamily)
open ArgumentReduction (Relation)
open V19BridgeProofEmission (Compiled reserve)
open V19BridgeProofPad (widen block extend)
open V19BridgeProofLive (external)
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
      V19GateStream.encode (block W k) := I.live ⟨n,j,t,f,fit⟩
  have same : adaptive U n (2^(width H n+k)) (external H n j t f).encode = some (widen W k) :=
    V19BridgeProofBlock.admitted (U := U) (n := n) (v := (external H n j t f).encode)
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

open private OwfCommit.V19OpeningMachineSender.call
  OwfCommit.V19OpeningMachineSender.pack_live from V19OpeningMachineSender

variable {R : Relation} (A : Program R) (n j : ℕ) (t : Transcript) (f : Saved)
local notation "d" => memory A.toHardware n
local notation "p" => width A.toHardware n
local notation "k" => reserve A.toHardware B n
local notation "padded" => extend p k

theorem run (compiled : Compiled A.toHardware L B U)
    (fit : (request A.toHardware n (j+1) t f).length ≤ L n)
    (boot : V19HeavyParentInstrument.Program (Option Saved) d) (ρ : State d) :
    (action U n (select U n (2^(p+k)) (external A.toHardware n j t f))).run (padded ρ) =
      ((V19OpeningMachineSender.send A n d boot (j+1) t (encode n d f)).run ρ).map
        (Option.map fun (m,c,σ) => (m,c,padded σ)) := by
  have ne : encode n d f ≠ [] := OwfCommit.V19OpeningMachineSender.pack_live n d f
  rw [measure compiled n j t f fit,V19BridgeProofPad.run_exact _ _ (V19BridgeProofBlock.blank A.toHardware n t f),
    V19BridgeProofLive.graph A n j t f,V19OpeningLiveObserver.measured_run,
    V19OpeningMachineSender.send,ite_eq_right ne,OwfCommit.V19OpeningMachineSender.call,
    V19OpeningMachineFrame.sendBytes_eq,V19OpeningMachine.dispatch_run,V19OpeningMachine.run_eq]

end
end OwfCommit.V19BridgeProofLift
