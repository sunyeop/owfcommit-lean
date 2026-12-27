import OwfCommit.Arguments.Implementation.Physical

/-! The splice preserves the entire measured operation, including the private state conditional on each report and all malformed graph programs. -/
namespace OwfCommit.ArgumentImplementationLive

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
  have eq := ArgumentImplementationPhysical.adaptive_congr gate (memory H n)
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
    rw [answer,ArgumentImplementationObserve.packet_eq,SharedOpening.report,bad]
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
      OpeningLiveObserver.measured A n (memory A.toHardware n) (j+1) t f := by
  unfold OpeningLiveObserver.measured
  apply congrArg ((op A.toHardware n t f).1.record (C := Word))
  funext i
  exact (ArgumentImplementationObserve.packet_eq ..).trans
    (OpeningLiveObserver.outcome A n (memory A.toHardware n) (j+1) t f i).symm

open private OwfCommit.OpeningMachineSender.call
  OwfCommit.OpeningMachineSender.pack_live from OwfCommit.Opening.OpeningMachineSender

local notation "d" => memory A.toHardware n

theorem run (compiled : Installed A.toHardware L B U)
    (fit : (request A.toHardware n (j+1) t f).length ≤ L n)
    (boot : HeavyParentInstrument.Program (Option Saved) d) (ρ : State d) :
    (action U n (select U n d (external A.toHardware n j t f))).run ρ =
      (OpeningMachineSender.send A n d boot (j+1) t (encode n d f)).run ρ := by
  have ne : encode n d f ≠ [] := OwfCommit.OpeningMachineSender.pack_live n d f
  rw [measure compiled n j t f fit,graph A n j t f,OpeningLiveObserver.measured_run,
    OpeningMachineSender.send,ite_eq_right ne,OwfCommit.OpeningMachineSender.call,
    OpeningMachineFrame.sendBytes_eq,OpeningMachine.dispatch_run,OpeningMachine.run_eq]

end
end OwfCommit.ArgumentImplementationLive
