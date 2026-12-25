import V19BridgeProofPhysical

/-! The splice preserves the entire measured operation, including the private state conditional on each report and all malformed graph programs. -/
namespace OwfCommit.V19BridgeProofLive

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
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

variable {H B U : Hardware} {L : ℕ → ℕ} (I : Installed H L B U)

def external (H : Hardware) (n j : ℕ) (t : Transcript) (f : Saved) :=
  Query.send n (j+1) t (encode n (memory H n) f)

include I in
theorem selected (n j : ℕ) (t : Transcript) (f : Saved)
    (fit : (request H n (j+1) t f).length ≤ L n) :
    select U n (memory H n) (external H n j t f) =
      ((op H n t f).1,if (op H n t f).2 = [false] then [false] else true::request H n (j+1) t f) := by
  have gate : output (U.gates.run n (external H n j t f).encode) =
      output (H.gates.run n (native H n t f).encode) := I.live ⟨n,j,t,f,fit⟩
  have eq := V19BridgeProofPhysical.adaptive_congr gate (memory H n)
  unfold select op adaptivePhysical
  rw [eq]
  cases adaptive H n (memory H n) (native H n t f).encode <;> rfl

include I in
theorem measure (n j : ℕ) (t : Transcript) (f : Saved)
    (fit : (request H n (j+1) t f).length ≤ L n) :
    action U n (select U n (memory H n) (external H n j t f)) =
      (op H n t f).1.record (fun i => decodeReport (answer H n t f i)) := by
  rw [record,selected I n j t f fit]
  apply congrArg ((op H n t f).1.record (C := Word))
  funext i
  by_cases bad : (op H n t f).2 = [false]
  · change decodeReport (observe (guarded U.observer) n
      ((if (op H n t f).2 = [false] then [false] else true::request H n (j+1) t f)
        ++ encodeNat i.val)).val = _
    rw [answer,V19BridgeProofObserve.packet_eq,V19SharedOpening.report,bad]
    simp [guarded_false,decodeReport]
  · have same : (observe (guarded U.observer) n
        (true::(request H n (j+1) t f ++ encodeNat i.val))).val = answer H n t f i :=
      I.observeLive ⟨⟨n,j,t,f,fit⟩,i⟩
    change decodeReport (observe (guarded U.observer) n
      ((if (op H n t f).2 = [false] then [false] else true::request H n (j+1) t f)
        ++ encodeNat i.val)).val = _
    rw [ite_eq_right bad]
    exact congrArg decodeReport same

variable {R : Relation} (A : Program R) (n j : ℕ) (t : Transcript) (f : Saved)

theorem graph :
    (op A.toHardware n t f).1.record (fun i => decodeReport (answer A.toHardware n t f i)) =
      V19OpeningLiveObserver.measured A n (memory A.toHardware n) (j+1) t f := by
  unfold V19OpeningLiveObserver.measured
  apply congrArg ((op A.toHardware n t f).1.record (C := Word))
  funext i
  exact (V19BridgeProofObserve.packet_eq ..).trans
    (V19OpeningLiveObserver.outcome A n (memory A.toHardware n) (j+1) t f i).symm

open private OwfCommit.V19OpeningMachineSender.call
  OwfCommit.V19OpeningMachineSender.pack_live from V19OpeningMachineSender

local notation "d" => memory A.toHardware n

theorem run (compiled : Installed A.toHardware L B U)
    (fit : (request A.toHardware n (j+1) t f).length ≤ L n)
    (boot : V19HeavyParentInstrument.Program (Option Saved) d) (ρ : State d) :
    (action U n (select U n d (external A.toHardware n j t f))).run ρ =
      (V19OpeningMachineSender.send A n d boot (j+1) t (encode n d f)).run ρ := by
  have ne : encode n d f ≠ [] := OwfCommit.V19OpeningMachineSender.pack_live n d f
  rw [measure compiled n j t f fit,graph A n j t f,V19OpeningLiveObserver.measured_run,
    V19OpeningMachineSender.send,ite_eq_right ne,OwfCommit.V19OpeningMachineSender.call,
    V19OpeningMachineFrame.sendBytes_eq,V19OpeningMachine.dispatch_run,V19OpeningMachine.run_eq]

end
end OwfCommit.V19BridgeProofLive
