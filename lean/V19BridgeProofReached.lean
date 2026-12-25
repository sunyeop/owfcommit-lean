import V19BridgeProofLift
import V19BridgeProofOutside

/-! All later calls of a reached sender use a live frame. Verify the actual emitted program within the protocol clock at every such call. -/
namespace OwfCommit.V19BridgeProofReached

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
open ArgumentReduction
open V19SharedOpeningProgram (Program uniformFamily uniformGenerators uniformGenerator_polynomial)
open V19BridgeProofEmission (reserve Compiled)
open V19BridgeProofPad (extend)
open V19BridgeProofPhysical (circuit action select)
open V19BridgeProofOutside (terminal)
open V19OpeningRequestBudget (queryLimit reached_request)
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)
local notation "wire" => V19PublicTheorem.protocol key f
local notation "live" => V19UniformPublicStop.live key f wire n
local notation "ref" => V19OpeningMachineSender.circuit A n D key f
local notation "L" => queryLimit D key f A
local notation "H" => A.toHardware
local notation "pbits" => width H n
local notation "mem" => memory H n
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "boot" => V19OpeningCoinExecution.source U D A wire n gen len
local notation "raw" => V19OpeningCoinExecution.sender U D A wire n gen len

open private OwfCommit.V19OpeningRequestBudget.transport from V19OpeningRequestBudget

theorem saved {j : ℕ} (x : Position ref wire n) (h : Reached ref wire n live (j+1) x) :
    ∃ frame : Saved, x.control = encode n mem frame := by
  let T := OwfCommit.V19OpeningRequestBudget.transport D key f A n
  have hit := (reached_iff_support ref wire n live (j+1) x).mp h
  rw [T.run (j+1),PMF.mem_support_map_iff] at hit
  obtain ⟨out,supported,hp⟩ := hit
  rcases out with _ | q
  · cases hp
  · have eq : T.position q = x := Option.some.inj hp
    subst x
    have rq := (reached_iff_support raw wire n live (j+1) q).mpr supported
    rw [V19UniformPublicStop.stopping] at rq
    obtain ⟨frame,ρ,u,_,_,rfl,_⟩ :=
      V19OpeningMachineReachable.reached_boot U D A wire n gen len (V19Abort.rule key f) q rq
    exact ⟨u.control,rfl⟩

theorem first_bound : (query n 0 [] []).length ≤ L n :=
  reached_request D key f A n (start ref wire n (fun _ => false)) (.start _) (Nat.zero_le _)

variable {B M : Hardware}

theorem simulate {limit : ℕ → ℕ} {k : ℕ}
    (C : Compiled H limit B M) (space : k = reserve H B n)
    (j : ℕ) (t : Transcript) (c : Word) (ρ : State mem)
    (initial : V19HeavyParentInstrument.Program (Option Saved) mem)
    (ok : ∃ frame : Saved, c = encode n mem frame)
    (fit : (query n (j+1) t c).length ≤ limit n) :
    (action M n (select M n (2^(pbits+k)) (.send n (j+1) t c))).run (extend pbits k ρ) =
      ((V19OpeningMachineSender.send A n mem initial (j+1) t c).run ρ).map
        (Option.map fun (m,c,σ) => (m,c,extend pbits k σ)) := by
  subst k
  obtain ⟨frame,rfl⟩ := ok
  exact V19BridgeProofLift.run A n j t frame C fit initial ρ

end
end OwfCommit.V19BridgeProofReached
