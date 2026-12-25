import V19FinishProofPlan
import V19FinishProofBank

/-! The checked witness test ignores the independent final seed.
Both endpoints use the same public basis decoder. -/

namespace OwfCommit.V19FinishProof
open ClassicalInteraction Matrix V19FlowProofPlan V19ResponderProofLocal
open V19MotionProof
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
open V19HeavyHistoryWorkspace V19RetainedWorkspace V19HeavyWorkspaceSender
open SourceStopExecution SourceStopExecution.Recorder V19CHVSharedTerminal
open V19HeavyParentInstrument V19PropagateProof
open V19ResponderProofEmbed (pull_constant pull_route)
open private OwfCommit.GroupedRepair.select from GroupedRepair
open private OwfCommit.V19RetainedWorkspace.onSlot_mul
  OwfCommit.V19RetainedWorkspace.onSlot_adj from V19RetainedWorkspace
open private OwfCommit.V19MotionProof.blank_slot from V19MotionProofShift
open private OwfCommit.V19MotionProof.select_slot OwfCommit.V19MotionProof.project from V19MotionProofSlot

open NativeSourcePair (Final)
open V19CHVJointOracle (lastProgram)
open private OwfCommit.V19CHVJointOracle.withCycle OwfCommit.V19CHVJointOracle.lastAt
  OwfCommit.V19CHVJointOracle.lastAfter from V19CHVJointOracle
open private OwfCommit.V19CHVSharedTerminal.firstAt OwfCommit.V19CHVSharedTerminal.continueFirst
  OwfCommit.V19CHVSharedTerminal.deadResult OwfCommit.V19CHVSharedTerminal.selectLast
  OwfCommit.V19CHVSharedTerminal.resumeToLast_seq from V19CHVSharedTerminal
open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open private OwfCommit.V19SourceInstrument.raw OwfCommit.V19SourceInstrument.continues
  OwfCommit.V19SourceInstrument.cycle from V19SourceInstrument

theorem ofInstrument {d : ℕ} {Y : Type} [Fintype Y]
    (K : Instrument Y d) (E : Y → Operator d) :
    pull (Program.ofInstrument K) E = ipull K E := rfl

theorem pull_report {d : ℕ} {Y Z : Type} (P : Program Y d) (f : Y → Z)
    (E : Z → Operator d) :
    pull (OwfCommit.V19CHVSourceInput.reportMap P f) E = pull P (E ∘ f) := rfl

theorem pull_draw {d : ℕ} {Y : Type} [Fintype Y] (μ : PMF Y) (B : Operator d) :
    pull (Program.draw μ d) (fun _ => B) = B := by
  change ipull (InstrumentComposition.sample μ d) (fun _ => B) = B
  rw [ipull_sample,← Finset.sum_smul]
  have prob : ∑ y, (μ y).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top μ i),show (∑ y, μ y) = 1 from (tsum_fintype μ).symm.trans μ.tsum_coe,
      ENNReal.toReal_one]
  rw [prob,one_smul]

def answer {α Image : Type} {sites padded d estimates seeds indices fingerprints : ℕ}
    (S : Operations sites padded d estimates seeds indices fingerprints Image)
    (site : Fin sites) (target : Fin indices → Bool) (witness : Fin d → α) (w : Fin d) : Option α :=
  if S.accepted w && target (S.index site w) then some (witness w) else none

def check {X α Image : Type} [Fintype X] {sites padded d estimates seeds indices fingerprints : ℕ}
    (J : Instrument X d) (W r : ℕ) [NeZero W]
    (S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image)
    (site : Fin sites) (target : Fin indices → Bool) (witness : Fin (localDim J) → α)
    (test : Option α → Bool) (o : Final (dim J W r) estimates seeds) : Operator (dim J W r) :=
  if test (o.bind fun p => answer S site target witness (focus J W r p.2.2)) then 1 else 0
variable {X α : Type} [Fintype X] {d D k : ℕ} {J : Instrument X d} {W r : ℕ} [NeZero W]
variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  {S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image}
  {I : Instrument (Option (Fin estimates)) d}
local notation "R" => (cyclic J W r S I)
local notation "N" => dim J W r
local notation "m" => localDim J
local notation "U" => (V19TrialDilation.forward J : Operator m)
local notation "Y" => Record indices fingerprints

local notation "Out" => Final N estimates seeds
local notation "Pair" => Option (Sum (Outcome estimates seeds indices fingerprints × Out) Out)
variable {site : Fin sites} {target : Fin indices → Bool} {witness : Fin (localDim J) → α}
  {encode : Operator D →ₗ[ℂ] Operator d} {A : Scheme α padded estimates seeds D k}
  {test : Option α → Bool}
local notation "ans" => (answer S site target witness)
local notation "simple" => (check J W r S site target witness test)
local notation "both" => (simple ∘ OwfCommit.V19CHVSharedTerminal.selectLast R site target)
local notation "won" => (fun o : Option α => if test o then (1 : Operator D) else 0)

variable [Nonempty (Fin seeds)]

structure Verified (J : Instrument X d)
    (S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image)
    (I : Instrument (Option (Fin estimates)) d)
    (site : Fin sites) (target : Fin indices → Bool) (witness : Fin (localDim J) → α)
    (encode : Operator D →ₗ[ℂ] Operator d)
    (A : Scheme α padded estimates seeds D k) : Prop where
  normal : Valid J S I encode A.steps
  first : ∀ e c g, FirstExact J (S.read c g) (S.repair e c g) target
    (answer S site target witness) encode (A.first e c g) A.firstTime
  last : LastExact J (answer S site target witness) encode A.last A.lastTime


theorem lastSome {d : ℕ} (P : Operations sites padded d estimates seeds indices fingerprints Image)
    (E : Final d estimates seeds → Operator d) (e : Fin estimates)
    (B : Operator d) (h : ∀ g : Fin seeds, ipull (Quantum.measure id) (fun w : Fin d => E (some (e,g,w))) = B) :
    pull (OwfCommit.V19CHVJointOracle.lastAfter P (some e)) E =
      (P.lookahead : Operator d)ᴴ * B * (P.lookahead : Operator d) := by
  rw [OwfCommit.V19CHVJointOracle.lastAfter,pull_continueWith,ofInstrument,ipull_apply,pull_continueWith]
  apply congrArg (fun M => (P.lookahead : Operator d)ᴴ * M * (P.lookahead : Operator d))
  simp only [pull_report,ofInstrument,Function.comp_def,h,pull_draw]

theorem Verified.last_read (H : Verified J S I site target witness encode A)
    {used : ℕ} (fits : used < W) (ht : test none = false) :
    Restricts J W r used (pull (lastProgram R true) simple)
      (encode (eval A.endRead A.endTime [] won)) := by
  rw [lastProgram,ite_eq_left rfl,pull_continueWith,ofInstrument,Scheme.endRead,Scheme.endTime,
    eval_bind,H.normal.estimate]
  apply restrict_estimate I
  intro a
  cases a with
  | none =>
    rw [OwfCommit.V19CHVJointOracle.lastAfter,pull_constant,Option.isSome_none,ite_eq_right (by decide),eval_constant]
    change Restricts _ _ _ _ (if test none then 1 else 0) (encode (if test none then 1 else 0))
    rw [ht,ite_eq_right (by decide),ite_eq_right (by decide),map_zero]
    exact restrict_zero
  | some e =>
    rw [lastSome R simple e (score test (ans ∘ focus J W r))
        (fun _ => diagonal_pull test (ans ∘ focus J W r)),
      Option.isSome_some,ite_eq_left rfl,H.last test ht]
    exact restrict_read test ans fits U

end
end OwfCommit.V19FinishProof
