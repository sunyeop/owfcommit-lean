import V19NPStreamGraph
import V19NPStreamGap
import V19NPLocalScoreSum

/-! The graph test's signed gap is a scalar expectation on the live
streamed paths, evaluated using only the opening operations of that path. -/
namespace OwfCommit.V19NPStreamGraphScore

open Matrix ClassicalInteraction ArgumentReduction ProverInstruments ProverResponseLaw
open V19NPLocalOpening V19NPLocalScoreSum V19NPOpeningAttack NativeSenderOpening
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

open private OwfCommit.V19NPLiveDensity.live OwfCommit.V19NPLiveDensity.value_some
  OwfCommit.V19NPLiveDensity.lookup_index from V19NPLiveDensity
open private OwfCommit.V19NPLocalScoreSum.score_zero from V19NPLocalScoreSum
open private OwfCommit.V19NPExternalPreparation.screen_cases from V19NPExternalPreparation
open private OwfCommit.ProverResponseLaw.support_map_finite from ProverResponseLaw

section Means

/-- A signed real expectation over measured outcomes. -/
def scoreMean {X : Type} (μ : PMF X) (f : X → ℝ) : ℝ := ∑' x, (μ x).toReal * f x

theorem scoreMean_congr {X : Type} (μ : PMF X) (f g : X → ℝ) (h : ∀ x ∈ μ.support, f x = g x) :
    scoreMean μ f = scoreMean μ g := by
  apply tsum_congr
  intro x
  by_cases lives : x ∈ μ.support
  · rw [h x lives]
  · have zero : μ x = 0 := not_ne_iff.mp fun ne => lives ((PMF.mem_support_iff _ _).mpr ne)
    simp [zero]

variable (S : OpeningTest) (P : BitProtocol) (n : ℕ)

theorem gap_eq_sub (ρ : Operator S.dim) : V19NPStreamGap.gap S P n ρ =
    scoreOn S P n false ρ - scoreOn S P n true ρ := by
  let verify i := P.verify n (S.transcript i) (S.bit i) (S.witness i)
  have split : V19NPStreamGap.cross S P n ρ = screened verify S.bit false ρ - screened verify S.bit true ρ := by
    ext i j : 1
    by_cases same : S.bit i = S.bit j <;>
      cases hi : P.verify n (S.transcript i) (S.bit i) (S.witness i) <;>
      cases hj : P.verify n (S.transcript j) (S.bit j) (S.witness j) <;>
      simp [V19NPStreamGap.cross,screened,EdgeDephasing.selection,XorHybrid.dephase,
        Matrix.sub_apply,verify,hi,hj,same]
  rw [V19NPStreamGap.gap,split,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  rfl

private theorem gap_scale (r : ℝ) (ρ : Operator S.dim) :
    V19NPStreamGap.gap S P n (r • ρ) = r * V19NPStreamGap.gap S P n ρ := by
  simpa using V19NPStreamGap.gap_sum S P n r (fun _ : Unit => ρ)

/-- Take the verified cross-bit gap before or after averaging finitely
many conditional states, using the same unconditional weights. -/
theorem gap_mean {X : Type} (μ : PMF X) (f : X → Operator S.dim) (finite : μ.support.Finite) :
    V19NPStreamGap.gap S P n (V19NPPathMean.mean μ f) =
      scoreMean μ (fun x => V19NPStreamGap.gap S P n (f x)) := by
  let : Fintype μ.support := finite.fintype
  let e : Fin (Fintype.card μ.support) ≃ μ.support := (Fintype.equivFin _).symm
  let W i := (μ (e i).val).toReal • f (e i).val
  rw [V19NPPathMean.enumerated μ e]
  calc
    _ = ∑ i, V19NPStreamGap.gap S P n (W i) := by
      simpa only [one_smul,one_mul] using V19NPStreamGap.gap_sum S P n 1 W
    _ = ∑ i, (μ (e i).val).toReal * V19NPStreamGap.gap S P n (f (e i).val) :=
      Finset.sum_congr rfl fun i _ => gap_scale S P n _ _
    _ = _ := by
      rw [← tsum_fintype (L := SummationFilter.unconditional (Fin (Fintype.card μ.support))),
        e.tsum_eq (fun x : μ.support => (μ x.val).toReal * V19NPStreamGap.gap S P n (f x.val))]
      apply tsum_subtype_eq_of_support_subset (s := μ.support)
        (f := fun x : X => (μ x).toReal * V19NPStreamGap.gap S P n (f x))
      intro x nz
      exact (PMF.mem_support_iff _ _).mpr (fun zero => nz (by simp [zero]))

end Means

section Graph

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) {base : BitProtocol} (n : ℕ) (valid : PublicStop.Rule)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)

local notation "I" => V19NPGenerator.install U gens
local notation "P₀" => valid.protocol base
local notation "Prepared₀" => Prepared ((V19NPGenerator.install U gens).machines.Memory A n) P₀ n
local notation "μ[" e "]" => V19NPStreamWire.selected U D A P₀ n valid gens (Fin.val e)

/-- On a live report the score is the quarter-weight coherent arm plus
the three-quarter-weight recorded arm. All rejected reports score zero. -/
def localScore {m : ℕ} (e : Fin m) (measureBit : Bool) (o : Option Prepared₀) : ℝ :=
  o.elim 0 (fun p => if OwfCommit.V19NPLiveDensity.live valid p then
    (1/4 : ℝ) * coherentTotal p e measureBit p.quantum.2.density +
    (3/4 : ℝ) * recordedTotal p e measureBit p.quantum.2.density else 0)

def localGap {m : ℕ} (e : Fin m) (o : Option Prepared₀) : ℝ :=
  localScore U A n valid gens e false o - localScore U A n valid gens e true o

private theorem forgetLive_some {o : Option Prepared₀} {p : Prepared₀}
    (h : V19NPPreEdge.forgetLive o = some p) : o = some p := by
  rcases o with _ | q
  · cases h
  · cases q <;> first | exact h | cases h

private theorem stream_support (rounds : 0 < (P₀).rounds n) {m : ℕ} (e : Fin m) (p : Prepared₀)
    (member : some p ∈ (μ[e]).support) : p ∈ (before I D A P₀ n).support := by
  rw [V19NPStreamWire.selected_law U D A P₀ n valid gens e.val rounds,V19NPSelectedWire.selected_eq,
    PMF.map_comp,PMF.mem_support_map_iff] at member
  obtain ⟨q,old,report⟩ := member
  have read : V19NPSelectedWire.screen I A P₀ n valid e.val q = some p :=
    forgetLive_some U A n valid gens (by simpa only [Function.comp_apply] using report)
  rcases OwfCommit.V19NPExternalPreparation.screen_cases I A P₀ n valid e.val q with dead | live
  · rw [dead] at read
    cases read
  · exact (Option.some.inj (live.symm.trans read)) ▸ old

private theorem stream_finite (rounds : 0 < (P₀).rounds n) {m : ℕ} (e : Fin m) :
    (μ[e]).support.Finite := by
  rw [V19NPStreamWire.selected_law U D A P₀ n valid gens e.val rounds,V19NPSelectedWire.selected_eq,PMF.map_comp]
  exact OwfCommit.ProverResponseLaw.support_map_finite _ _ (before_finite I D A P₀ n (gens A n).finite)

variable {size : ℕ} (idx : Fin size ≃ (before (V19NPGenerator.install U gens) D A (valid.protocol base) n).support)
  (m : ℕ) (capacity : V19NPResponseRegisters.Capacity idx m) (positive : 0 < m)

local notation "L₀" => V19NPResponseRegisters.length idx m capacity positive
local notation "value" => V19NPLiveDensity.value valid idx m capacity positive

def graphGap : ℝ := (L₀).test.signedGap P₀ n

private theorem value_score (e : Fin m) (b : Bool) (i : Fin size) :
    scoreOn (L₀).test P₀ n b (value e (some (idx i).val)) = localScore U A n valid gens e b (some (idx i).val) := by
  rw [OwfCommit.V19NPLiveDensity.value_some]
  unfold localScore
  simp only [Option.elim_some]
  by_cases live : OwfCommit.V19NPLiveDensity.live valid (idx i).val = true
  · rw [ite_eq_left live,ite_eq_left live,OwfCommit.V19NPLiveDensity.lookup_index]
    exact atEdge_score idx m capacity positive i e b (idx i).val.quantum.2.density
  · rw [ite_eq_right live,ite_eq_right live]
    exact OwfCommit.V19NPLocalScoreSum.score_zero _ _ _ _

private theorem gap_live (rounds : 0 < (P₀).rounds n) (e : Fin m) (o : Option Prepared₀)
    (member : o ∈ (μ[e]).support) :
    V19NPStreamGap.gap (L₀).test P₀ n (value e o) = localGap U A n valid gens e o := by
  rcases o with _ | p
  · rw [gap_eq_sub]
    change scoreOn (L₀).test P₀ n false 0 - scoreOn (L₀).test P₀ n true 0 = 0 - 0
    rw [show scoreOn (L₀).test P₀ n false 0 = 0 from OwfCommit.V19NPLocalScoreSum.score_zero _ _ _ _,
      show scoreOn (L₀).test P₀ n true 0 = 0 from OwfCommit.V19NPLocalScoreSum.score_zero _ _ _ _]
  · obtain ⟨i,eq⟩ := idx.surjective ⟨p,stream_support U D A n valid gens rounds e p member⟩
    have same : (idx i).val = p := congrArg Subtype.val eq
    rw [← same,gap_eq_sub,localGap,value_score U D A n valid gens idx m capacity positive e false i,
      value_score U D A n valid gens idx m capacity positive e true i]

/-- The original graph test's signed gap is the uniform average of
path-local signed scores under each actual streamed fixed-slot law. -/
theorem signedGap_eq (rounds : 0 < (P₀).rounds n) :
    (L₀).test.signedGap P₀ n = (m : ℝ)⁻¹ *
      ∑ e : Fin m, scoreMean μ[e] (localGap U A n valid gens e) := by
  let ρ (e : Fin m) := V19NPPathMean.mean μ[e] (value e)
  calc
    _ = V19NPStreamGap.gap (L₀).test P₀ n ((m : ℝ)⁻¹ • ∑ e, ρ e) := by
      rw [(L₀).test.signedGap_eq_trace_validCrossBitTerms,V19NPStreamGap.gap]
      apply congrArg (fun X : Operator (L₀).test.dim => ((L₀).test.effect * X).trace.re)
      ext i j : 1
      simp only [OpeningTest.validCrossBitTerms,V19NPStreamGap.cross]
      split
      · rename_i verified
        rw [Finset.smul_sum]
        exact (V19NPStreamGraph.average_entry U D A n valid gens idx m capacity positive rounds i j verified.2.2).symm
      · rfl
    _ = _ := by
      rw [V19NPStreamGap.gap_sum]
      apply congrArg ((m : ℝ)⁻¹ * ·)
      apply Finset.sum_congr rfl
      intro e _
      change V19NPStreamGap.gap (L₀).test P₀ n (V19NPPathMean.mean μ[e] (value e)) = _
      rw [gap_mean _ _ _ _ _ (stream_finite U D A n valid gens rounds e)]
      exact scoreMean_congr _ _ _ (gap_live U D A n valid gens idx m capacity positive rounds e)

end Graph

section Compact

set_option allowUnsafeReducibility true in
attribute [local irreducible] V19NPGenerator.slots

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) {base : BitProtocol} (n : ℕ) (valid : PublicStop.Rule)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)

local notation "I" => V19NPGenerator.install U gens
local notation "P₀" => valid.protocol base
local notation "count" => V19NPGenerator.slots U gens D width A n
local notation "B" => V19NPStreamWire.circuit U D A P₀ n gens

variable {size : ℕ} (idx : Fin size ≃ (before (V19NPGenerator.install U gens) D A (valid.protocol base) n).support)
  (S : OpeningTest) (finish : Transcript → Option (V19NPStreamSource.Frame (U.Control A n)) →
    Preparation (gens A n).memory S.dim)

def fixedGap (slot : ℕ) : ℝ :=
  let C := (B) slot
  (test (install C S (restrictToTranscript C S finish)) P₀ n (valid.valid n)).signedGap P₀ n

def uniformGap : ℝ :=
  (test (V19NPStreamMixture.guardedCircuit U D A P₀ n gens width S finish) P₀ n (valid.valid n)).signedGap P₀ n

/-- Compare the compact and graph tests by the average scalar discrepancy
of the actual fixed-slot openings and their history-local scores. -/
theorem uniform_gap_sub (capacity : @V19NPResponseRegisters.Capacity K R I D A P₀ n size idx count)
    (positive : 0 < count) (rounds : 0 < (P₀).rounds n) :
    uniformGap U D A n (base := base) valid gens width S finish -
      graphGap U D A n (base := base) valid gens idx count capacity positive =
      (count : ℝ)⁻¹ * ∑ e : Fin count,
        (fixedGap U D A n (base := base) valid gens S finish e.val -
          scoreMean (V19NPStreamWire.selected U D A P₀ n valid gens e.val) (localGap U A n valid gens e)) := by
  have compact : uniformGap U D A n (base := base) valid gens width S finish =
      (count : ℝ)⁻¹ * ∑ e : Fin count, fixedGap U D A n (base := base) valid gens S finish e.val :=
    V19NPStreamGap.uniform S P₀ n U D A gens width valid finish rounds
  have original : graphGap U D A n (base := base) valid gens idx count capacity positive =
      (count : ℝ)⁻¹ * ∑ e : Fin count,
        scoreMean (V19NPStreamWire.selected U D A P₀ n valid gens e.val) (localGap U A n valid gens e) :=
    signedGap_eq U D A n valid gens idx count capacity positive rounds
  rw [compact,original,Finset.sum_sub_distrib,mul_sub]

end Compact
end
end OwfCommit.V19NPStreamGraphScore
