import OwfCommit.Arguments.Implementation.Lift
import OwfCommit.Arguments.Implementation.Outside

/-! All later calls of a reached sender use a live frame. Verify the actual emitted program within the protocol clock at every such call. -/
namespace OwfCommit.ArgumentImplementationReached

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
open ArgumentReduction
open SharedOpeningProgram (Program uniformFamily uniformGenerators uniformGenerator_polynomial)
open ArgumentImplementationEmission (reserve Compiled)
open ArgumentImplementationPad (extend)
open ArgumentImplementationPhysical (circuit action select)
open ArgumentImplementationOutside (terminal)
open OpeningRequestBudget (queryLimit reached_request)
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)
local notation "wire" => PublicTheorem.protocol key f
local notation "live" => UniformPublicStop.live key f wire n
local notation "ref" => OpeningMachineSender.circuit A n D key f
local notation "L" => queryLimit D key f A
local notation "H" => A.toHardware
local notation "pbits" => width H n
local notation "mem" => memory H n
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "boot" => OpeningCoinExecution.source U D A wire n gen len
local notation "raw" => OpeningCoinExecution.sender U D A wire n gen len

open private OwfCommit.OpeningRequestBudget.transport from OwfCommit.Opening.OpeningRequestBudget

theorem saved {j : ℕ} (x : Position ref wire n) (h : Reached ref wire n live (j+1) x) :
    ∃ frame : Saved, x.control = encode n mem frame := by
  let T := OwfCommit.OpeningRequestBudget.transport D key f A n
  have hit := (reached_iff_support ref wire n live (j+1) x).mp h
  rw [T.run (j+1),PMF.mem_support_map_iff] at hit
  obtain ⟨out,supported,hp⟩ := hit
  rcases out with _ | q
  · cases hp
  · have eq : T.position q = x := Option.some.inj hp
    subst x
    have rq := (reached_iff_support raw wire n live (j+1) q).mpr supported
    rw [UniformPublicStop.stopping] at rq
    obtain ⟨frame,ρ,u,_,_,rfl,_⟩ :=
      OpeningMachineReachable.reached_boot U D A wire n gen len (ExchangeGrammar.rule key f) q rq
    exact ⟨u.control,rfl⟩

theorem first_bound : (query n 0 [] []).length ≤ L n :=
  reached_request D key f A n (start ref wire n (fun _ => false)) (.start _) (Nat.zero_le _)

variable {B M : Hardware}

theorem simulate {limit : ℕ → ℕ} {k : ℕ}
    (C : Compiled H limit B M) (space : k = reserve H B n)
    (j : ℕ) (t : Transcript) (c : Word) (ρ : State mem)
    (initial : HeavyParentInstrument.Program (Option Saved) mem)
    (ok : ∃ frame : Saved, c = encode n mem frame)
    (fit : (query n (j+1) t c).length ≤ limit n) :
    (action M n (select M n (2^(pbits+k)) (.send n (j+1) t c))).run (extend pbits k ρ) =
      ((OpeningMachineSender.send A n mem initial (j+1) t c).run ρ).map
        (Option.map fun (m,c,σ) => (m,c,extend pbits k σ)) := by
  subst k
  obtain ⟨frame,rfl⟩ := ok
  exact ArgumentImplementationLift.run A n j t frame C fit initial ρ

end
end OwfCommit.ArgumentImplementationReached
