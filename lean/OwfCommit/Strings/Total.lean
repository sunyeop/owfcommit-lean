import OwfCommit.Strings.Advance
import OwfCommit.Strings.Average

/-! Exact scores, including rejection and padded outcomes. We average
the signed gaps before taking an absolute value. -/
namespace OwfCommit.StringCommitment

open ProverInitializationScript (Script)
open SharedOpening (blankState)
open NPStreamGraphScore (scoreMean scoreMean_congr)
open ArgumentImplementationPad (extend)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPhysical (circuit)
open SharedOpeningProgram (Hardware)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2500

open NativeSenderOpening (Position process reply endTest)
open PrefixExecution (Process)
open NPStreamRounds (read pair)
open FiniteGateSet (basis)

open TerminalCircuitPaths (finite mean_bind)
open OpeningMixture (score)
open private OwfCommit.NPApproximatePrefix.mean_map OwfCommit.NPApproximatePrefix.mean_pure
  from OwfCommit.Arguments.Provers.ApproximatePrefix
open private OwfCommit.ProverResponseLaw.support_bind_finite from OwfCommit.Arguments.Graph.ProverResponseLaw

section Means
variable (C : NativeSenderOpening.Circuit) (P : BitProtocol) (n : ℕ)

def terminalValue (b : Bool) (o : Option (Position C P n)) :=
  score (endTest C P n o) P n b

theorem terminal_none (b : Bool) : terminalValue C P n b none = 0 := by
  have eq : (endTest C P n none).effect = 0 := rfl
  simp only [terminalValue,score,eq,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]

theorem terminal_mean (live : Transcript → Bool) (b : Bool) :
    score (NativeSenderOpening.test C P n live) P n b =
    scoreMean (NativeSenderOpening.run C P n live) (terminalValue C P n b) := by
  let μ := NativeSenderOpening.run C P n live
  let e := NativeSenderOpening.index C P n live
  let f := terminalValue C P n b
  rw [NativeSenderOpening.score_test]
  change (∑ i, (μ (e i).val).toReal * f (e i).val) = ∑' x, (μ x).toReal * f x
  rw [← tsum_fintype (L := SummationFilter.unconditional _),
    e.tsum_eq (fun x : μ.support => (μ x.val).toReal * f x.val)]
  apply tsum_subtype_eq_of_support_subset (s := μ.support)
    (f := fun x => (μ x).toReal * f x)
  intro x nz
  exact (PMF.mem_support_iff _ _).mpr (fun h => nz (by simp [h]))

end Means

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)
    (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))

local notation "C₀" => circuit B n ⟨A.width n+k,seed.word⟩
local notation "L₀" => (fun _ : Transcript => true)
local notation "F₀" => process C₀ P n L₀

local notation "R₀" => P.rounds n
local notation "T₀" => terminalValue C₀ P n
local notation "μ" => pastLaw P A n
local notation "ξ" => current P A n R₀

theorem routed_finite (j : ℕ) (i : Fin (m n)) (x : Result A n) (r : Tape P n) :
    (routed P A n B k seed j i x r).support.Finite := by
  rw [routed,PMF.support_map]
  exact (finite _ _ [] _).image _

theorem position_finite (j : ℕ) (i : Index m n) :
    (onePosition P A n B k seed j i).support.Finite := by
  unfold onePosition
  split
  · exact OwfCommit.ProverResponseLaw.support_bind_finite _ _ (finite _ _ [] _)
      (fun _ => OwfCommit.ProverResponseLaw.support_bind_finite _ _ (Set.toFinite _)
        (fun _ => routed_finite ..))
  · simp [PMF.support_pure]

variable (a : Uniform A) (H : Implements P A n B k seed)

include a H in
theorem current_mean (i : Fin (m n)) (b : Bool) (x : Result A n)
    (hx : x ∈ (μ i.val).support) (r : Tape P n) :
    scoreMean (routed P A n B k seed R₀ i x r) (T₀ b) =
      scoreMean ((ξ x r).bind (tailLaw P A n i.val x)) (entry P A n i b) := by
  have fin : (ξ x r).support.Finite := finite _ _ [] _
  rw [routed,mean_bind _ (tailLaw P A n i.val x) _ fin (fun _ => finite _ _ [] _)]
  refine (OwfCommit.NPApproximatePrefix.mean_map _ _ _ fin).trans ?_
  apply scoreMean_congr
  intro y hy
  let q := window P A n a R₀ i x r y hx hy
  refine (H.finish q y.2 b).trans ?_
  unfold after
  apply scoreMean_congr
  intro z hz
  have eq : slot P n i.val z.1.1 = y.1.1 := slot_eq a n q y.2 z hz
  rw [entry,eq]
  rfl

include a H in
theorem score_position (b : Bool) (i : Index m n) :
    scoreMean (onePosition P A n B k seed R₀ i) (T₀ b) = average P A n b i := by
  by_cases h : i.val < m n
  · let s : Fin (m n) := ⟨i.val,h⟩
    have fp : (μ i.val).support.Finite := finite _ _ [] _
    have fc : (coins P n).support.Finite := Set.toFinite _
    have fr (x : Result A n) (r : Tape P n) :
        ((ξ x r).bind (tailLaw P A n i.val x)).support.Finite :=
      OwfCommit.ProverResponseLaw.support_bind_finite _ _ (finite _ _ [] _) (fun _ => finite _ _ [] _)
    rw [onePosition,dite_eq_left h,average,dite_eq_left h,committed_split P A n s,
      mean_bind _ _ _ fp (fun _ => OwfCommit.ProverResponseLaw.support_bind_finite _ _
        fc (fun _ => routed_finite ..)),
      mean_bind _ _ _ fp (fun x => OwfCommit.ProverResponseLaw.support_bind_finite _ _ fc (fr x))]
    apply scoreMean_congr
    intro x hx
    rw [mean_bind _ _ _ fc (fun _ => routed_finite ..),mean_bind _ _ _ fc (fr x)]
    exact congrArg (scoreMean _) (funext (current_mean P A n B k seed a H s b x hx))
  · rw [onePosition,dite_eq_right h,average,dite_eq_right h]
    exact (OwfCommit.NPApproximatePrefix.mean_pure _ _).trans (terminal_none ..)

include a H in
/-- For either challenge, the compiled sender realizes the uniform average
over padded positions, including the zero contribution of rejected runs. -/
theorem realized_score (pos : 0 < P.rounds n) (b : Bool) :
    score (NativeSenderOpening.test C₀ P n L₀) P n b =
      scoreMean (choose m n) (average P A n b) := by
  rw [terminal_mean,NativeSenderOpening.run,positions_run P A n B k seed a H R₀ pos le_rfl,
    allPositions,mean_bind _ _ _ (Set.toFinite _) (position_finite P A n B k seed R₀)]
  exact congrArg (scoreMean _) (funext (score_position P A n B k seed a H b))

include a H in
/-- Taking the difference of the two physical scores gives the string gap
divided by the exact number of equally likely indices. -/
theorem realized_gap (pos : 0 < P.rounds n) :
    (NativeSenderOpening.test (SenderMachine.interpreter.circuit P B n) P n L₀).signedGap P n =
      ((2^indexWidth (m n) : ℕ) : ℝ)⁻¹ * gap P A n := by
  rw [ArgumentImplementationPhysical.actual,H.source]
  have eq := realized_score P A n B k seed a H pos
  exact (congrArg₂ (· - ·) (eq false) (eq true)).trans (avg_gap P A n)

end
end OwfCommit.StringCommitment
