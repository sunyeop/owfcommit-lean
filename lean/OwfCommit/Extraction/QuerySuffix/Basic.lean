import OwfCommit.Extraction.QuerySuffix.Checked
import OwfCommit.Extraction.QuerySuffix.Native
import OwfCommit.Recording.Construction.Reach
import OwfCommit.Extraction.CandidateCheck.Native

/-! Finish a selected query using the public clock and the actual
checked controller. Only reachable post-job coordinates are used. -/
namespace OwfCommit.QuerySuffix

open ClassicalInteraction
open PublicHashKey (Index)
open SenderMachine (Program width memory)
open HonestSuffixCode (Point point)
open MeasuredProgramPlan (Plan)
open RecorderControllerConcrete (parameters)
open RecorderControllerNative (slice)
open RecorderControllerSetup (rel)
export QuerySuffixNative (live)
export QuerySuffixReport (report_pull)
export QuerySuffixChecked (final_of_tracks)
open CHVPrefixExecution (Schedule Pick Coord Tape target)
open CHVWireOracle (completeProgram)
open TrialWireValid (start)
export QuerySuffixSize (ticks limit ticks_code limit_code limit_poly pre_le post_le pre_length post_length)
open QuerySuffixPad (pad_live)
export QuerySuffixRun (dim jobs run stop length bounded serves jobs_serves)
open ResponseSamplerLink (Live Final)
open MarkedDecomposition (componentCopies)
open SelectedSourceIH (copyStart)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ResponseSamplerLink.Final
  ResponseSamplerEmbed.route CHVSharedTerminal.checkedProgram RepairOperation.Restricts
  CandidateCheck.focus ResponseSamplerSubset.Tracks CandidateCheck.endpoint
  RecorderConstructionTag.report

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : Program) (b k left right : ℕ)
    (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
    {contexts : ℕ}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "G" => parameters I f n h sign a P A
local notation "X" => (((G).setup b).input b).native
local notation "i" => componentCopies S n c j
local notation "stage" => copyStart I.wire f n i
local notation "entry" => start (p := width A n) rfl left right
local notation "R₀" => rel G b (slice entry) stage
local notation "bound" => ThresholdParameters.output n 0 + TreeSourceExtraction.pivots n (d n) ≤ k

open RecorderConstructionTag (report)
open RecorderConstructionReach (tracks)
open CandidateCheck (endpoint Works Scheme)
open RecorderControllerSetup (installed)

include h in
theorem start_lt (idx : Fin ((S).copies.count n)) :
    copyStart I.wire f n idx < (PublicTheorem.protocol I.wire f).rounds n := by
  change idx.val * (S).copies.span n <
    (if (S).normal n then (S).copies.count n * (S).copies.span n else 1)
  rw [ite_eq_left h]
  exact Nat.mul_lt_mul_of_pos_right idx.isLt (Nat.zero_lt_succ _)

variable (ctx : PMF (Fin contexts)) (v : (Schedule (normal := h) c j ctx).Context)
    (pick : Pick ((((parameters I f n h sign a P A).setup b).input b).native)) (τ : Tape n (d n)) (q : Point)
    {z t : ℕ}

local notation "label₀" => target (b := b) c j ctx v

theorem final (E : Point → Plan (Option (Bits n)) (dim A n left right) k)
    (short : (point q).length ≤ z) (fuel : A.gates.fuel n ≤ k) (cap : bound)
    (last : ∀ x, (point x).length ≤ limit A I f n z →
      Final R₀ (E x) t (endpoint G b c j ctx v.1 pick τ x label₀)) :
    Final R₀ (run A I f n k left right i pick.site q E) (ticks I f n+t)
      (report X c j ctx v (some (pick,τ,q))) := by
  have pre := live h sign a P A b k left right c j v.1 pick q fuel cap
  refine final_of_tracks G b c j ctx v pick τ q
    (U := jobs A I f n k left right i pick.site q) (s := ticks I f n)
    (t := t) (R := R₀) (stop E) (tracks G b entry stage stage pre) rfl ?_
  rintro x ⟨hist,_,eq⟩
  exact last x (QuerySuffixRun.length A I f n k left right i pick.site q short hist eq)

local notation "Q₀" => installed G b

theorem verified
    (E : Point → Scheme (Bits n) (Q₀).padded (Q₀).estimates
      (2^TreeSourceExtraction.fingerprintBits (d n) b) (dim A n left right) k)
    (short : (point q).length ≤ z) (fuel : A.gates.fuel n ≤ k) (cap : bound)
    (duration : ∀ x, (point x).length ≤ limit A I f n z → (E x).time (Q₀).T = t)
    (works : ∀ x, (point x).length ≤ limit A I f n z →
      Works G b c j ctx v.1 pick τ x label₀ (slice entry) (E x)) :
    Final R₀ (run A I f n k left right i pick.site q (fun x => (E x).plan pick))
      (ticks I f n+t) (report X c j ctx v (some (pick,τ,q))) := by
  refine final h sign a P A b k left right c j ctx v pick τ q _ short fuel cap ?_
  intro x size
  rw [← duration x size]
  exact CandidateCheck.ready G b c j ctx v.1 pick τ x label₀ (slice entry) (E x)
    stage (start_lt h i) (works x size)

end
end OwfCommit.QuerySuffix
