import OwfCommit.Arguments.Implementation.Reached
import OwfCommit.Arguments.Implementation.Prefix

/-! Reduce the opening comparison to one first-call law and one terminal inequality. All later transitions use the fixed gate and observer tables built from the graph program. -/
namespace OwfCommit.ArgumentImplementationGap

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
open ArgumentImplementationPrefix (Prefix)
open ArgumentImplementationReached (simulate saved first_bound)
open ArgumentImplementationOutside (same_source same_first same_terminal)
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

open private OwfCommit.NPNativeCompiler.rounds_pos from OwfCommit.Arguments.Provers.NativeCompiler

/-- Only the initial memory, public report and posterior state for the first
external send enter this condition. The internal measurement labels are free. -/
structure Start (B : Hardware) where
  extra : ℕ
  seed : SharedOpening.Word (2^(pbits+extra)) (2^(pbits+extra))
  allocation : sourcePhysical B n = ⟨pbits+extra,seed⟩
  law : let S : SourceWord := ⟨pbits+extra,seed⟩
    ((circuit B n S).send 0 [] []).run (circuit B n S).initial =
      (((ref).send 0 [] []).run (ref).initial).map
        (Option.map fun (m,c,σ) => (m,c,extend pbits extra σ))

namespace Start
variable {B M : Hardware} (s : Start D key f A n B)
local notation "seedWord" => (⟨pbits+s.extra,s.seed⟩ : SourceWord)
local notation "target" => circuit M n seedWord

theorem width_eq : width B n = pbits+s.extra := congrArg SourceWord.memoryBits s.allocation

theorem reserve_eq : s.extra = reserve H B n := by
  rw [reserve,s.width_eq D key f A n,Nat.add_sub_cancel_left]

theorem room : pbits+s.extra ≤ B.gates.fuel n := by
  rw [← s.width_eq D key f A n]
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (SenderMachine.source_size B n))

theorem actual (I : Compiled H L B M) :
    SenderMachine.interpreter.circuit wire M n = target := by
  rw [ArgumentImplementationPhysical.actual,same_source I (first_bound D key f A n),s.allocation]

def prefixRun (I : Compiled H L B M) : Prefix ref target wire n live where
  control := id
  state := extend pbits s.extra
  first := by
    have eq := same_first I (first_bound D key f A n) seedWord
    change ((target).send 0 [] []).run (target).initial = _
    rw [eq]
    exact s.law
  next := fun j clock x h =>
    simulate A n I (s.reserve_eq D key f A n) j x.transcript x.control x.state boot
      (saved D key f A n x h) (reached_request D key f A n x h clock.le)

def last (x : Position ref wire n) : OpeningTest :=
  terminal B n (2^(pbits+s.extra)) x.transcript x.control (extend pbits s.extra x.state)

theorem local_eq (I : Compiled H L B M) (x : Position ref wire n)
    (reach : Reached ref wire n live ((wire).rounds n) x) :
    localTest target wire n ((s.prefixRun D key f A n I).position x) =
      s.last D key f A n x :=
  same_terminal I (reached_request D key f A n x reach le_rfl)
    (s.room D key f A n) (extend pbits s.extra x.state)

def Check (scale err : ℝ) : Prop :=
  ∀ x : Position ref wire n, Reached ref wire n live ((wire).rounds n) x →
    scale * (localTest ref wire n x).signedGap wire n ≤ (s.last D key f A n x).signedGap wire n + err

theorem lower (I : Compiled H L B M) (scale err : ℝ) (nonneg : 0 ≤ err)
    (ok : s.Check D key f A n scale err) :
    scale * NPStreamReduction.expectedGap D U gen len key f A n ≤
      OpeningAdvantage.actualGap SenderMachine.interpreter key f M n + err := by
  rw [← OpeningMachineSender.gap A n D key f,OpeningAdvantage.actualGap,s.actual D key f A n I]
  apply (s.prefixRun D key f A n I).lower (OwfCommit.NPNativeCompiler.rounds_pos key f n) scale err nonneg
  intro x h
  rw [s.local_eq D key f A n I x h]
  exact ok x h

end Start
end
end OwfCommit.ArgumentImplementationGap
