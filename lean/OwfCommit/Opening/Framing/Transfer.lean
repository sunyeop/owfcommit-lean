import OwfCommit.Opening.OpeningAdvantage
import OwfCommit.Opening.OpeningMeasurement
import OwfCommit.Model.SemanticUniformity

/-! A terminal comparison for the graph reduction that is insensitive to
same-bit coherence and to diagonal noise.  The scale is allowed to decrease
polynomially.  Only a finite set of sender programs is needed, and which of
them meets the comparison may depend arbitrarily on the security length. -/
namespace OwfCommit.OpeningFramingTransfer

open Matrix Filter ArgumentReduction ProverInstruments NativeSenderOpening
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {P : BitProtocol} {n : ℕ} {S T : OpeningTest} {scale err : ℝ}

/-- Compare only the part of the density removed by measuring the opening
bit. The matrix may compress the source and need not be an isometry.
Readout errors are charged to individual source populations. -/
structure CrossCheck (P : BitProtocol) (n : ℕ) (S T : OpeningTest) (scale err : ℝ) where
  map : Matrix (Fin T.dim) (Fin S.dim) ℂ
  cross : T.validCrossBitTerms P n = map * S.validCrossBitTerms P n * mapᴴ
  row : ∀ i, (∑ j, ‖((scale • S.effect - mapᴴ * T.effect * map) i j) *
    (S.validCrossBitTerms P n j i)‖) ≤ err * (S.state i i).re

/-- No comparison of the two individual acceptance probabilities is used. -/
theorem CrossCheck.lower (C : CrossCheck P n S T scale err) (nonneg : 0 ≤ err) :
    scale * S.signedGap P n ≤ T.signedGap P n + err := by
  let F := scale • S.effect - C.mapᴴ * T.effect * C.map
  let X := S.validCrossBitTerms P n
  have bound : (F * X).trace.re ≤ err := by
    calc
      _ = ∑ i, (∑ j, F i j * X j i).re := by
        simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
      _ ≤ ∑ i, err * (S.state i i).re := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.re_sum]
        exact (Finset.sum_le_sum (fun j _ => Complex.re_le_norm (F i j * X j i))).trans (C.row i)
      _ = err * S.state.trace.re := by rw [← Finset.mul_sum,Matrix.trace,Complex.re_sum]; rfl
      _ ≤ err := by simpa only [mul_one] using mul_le_mul_of_nonneg_left S.trace_le_one nonneg
  have transported : (T.effect * T.validCrossBitTerms P n).trace =
      (C.mapᴴ * T.effect * C.map * X).trace := by
    rw [C.cross,← Matrix.mul_assoc,Matrix.trace_mul_comm _ C.mapᴴ]
    simp only [X,Matrix.mul_assoc]
  rw [OpeningTest.signedGap_eq_trace_validCrossBitTerms,
      OpeningTest.signedGap_eq_trace_validCrossBitTerms,transported]
  dsimp only [F] at bound
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
      Complex.sub_re,Complex.smul_re,smul_eq_mul] at bound
  exact sub_le_iff_le_add'.mp bound

/-- Exact action on the supported, valid, opposite-bit entries suffices.
No equation is imposed on the other entries of the pulled-back effect. -/
def exactCheck (M : Matrix (Fin T.dim) (Fin S.dim) ℂ)
    (cross : T.validCrossBitTerms P n = M * S.validCrossBitTerms P n * Mᴴ)
    (read : ∀ i j, S.validCrossBitTerms P n j i ≠ 0 →
      (Mᴴ * T.effect * M) i j = (scale • S.effect) i j) :
    CrossCheck P n S T scale 0 where
  map := M
  cross := cross
  row i := by
    rw [zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : S.validCrossBitTerms P n j i = 0
    · simp [h]
    · simp [Matrix.sub_apply,read i j h]

open private OwfCommit.NPPrecisionSoundness.absorb_two from OwfCommit.Arguments.Provers.PrecisionSoundness

/-- The precision budget pays one power for the additive error after a
polynomial dilution of the gap.  A single index works infinitely often. -/
theorem select {ι : Type} [Finite ι] (source : ℕ → ℝ) (actual : ι → ℕ → ℝ)
    (t loss : ℕ)
    (large : ∃ᶠ n in atTop, inversePower n t ≤ source n)
    (cover : ∀ᶠ n in atTop, ∃ i, inversePower n loss * source n ≤
      actual i n + inversePower n (loss+t+1)) :
    ∃ i, ∃ᶠ n in atTop,
      inversePower n t ≤ source n ∧ inversePower n (loss+t+1) ≤ actual i n := by
  apply frequently_exists.mp
  refine ((large.and_eventually cover).and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨⟨big,i,good⟩,hn⟩
  refine ⟨i,big,?_⟩
  have pos : 0 ≤ inversePower n loss := by unfold inversePower; positivity
  have prod : inversePower n (loss+t) = inversePower n loss * inversePower n t := by
    rw [inversePower,pow_add]; rfl
  have small := (OwfCommit.NPPrecisionSoundness.absorb_two (k := loss+t) hn).trans
    (prod.le.trans ((mul_le_mul_of_nonneg_left big pos).trans good))
  linarith only [small]

section Histories

open private OwfCommit.NativeSenderOpening.run_finite from OwfCommit.Binding.NativeSenderOpening

variable {C B : Circuit} {live : Transcript → Bool}

private theorem mean_gap (C : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) :
    (test C P n live).signedGap P n =
      MarkedMass.mean (run C P n live) (index C P n live)
        (fun p => (endTest C P n p).signedGap P n) := by
  change OpeningMixture.score (test C P n live) P n false -
    OpeningMixture.score (test C P n live) P n true = _
  rw [score_test,score_test,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub]
  rfl

/-- A joint run may pair histories with different private memory, control
and abort behavior. The record-specific errors need only have small mean.
Here both abort outcomes retain their original, unconditional weights. -/
theorem joint_lower (μ : PMF (Option (Position C P n) × Option (Position B P n)))
    (src : μ.map Prod.fst = run C P n live) (dst : μ.map Prod.snd = run B P n live)
    (budget : Option (Position C P n) × Option (Position B P n) → ℝ)
    (nonneg : ∀ z ∈ μ.support, 0 ≤ budget z)
    (localCheck : ∀ z ∈ μ.support, Nonempty
      (CrossCheck P n (endTest C P n z.1) (endTest B P n z.2) scale (budget z)))
    (cost : ∀ {k : ℕ} (e : Fin k ≃ μ.support), MarkedMass.mean μ e budget ≤ err) :
    scale * (test C P n live).signedGap P n ≤ (test B P n live).signedGap P n + err := by
  have finite : μ.support.Finite := ((OwfCommit.NativeSenderOpening.run_finite C P n live (P.rounds n)).prod
      (OwfCommit.NativeSenderOpening.run_finite B P n live (P.rounds n))).subset (by
    intro z hz
    have one := (PMF.mem_support_map_iff Prod.fst μ z.1).mpr ⟨z,hz,rfl⟩
    have two := (PMF.mem_support_map_iff Prod.snd μ z.2).mpr ⟨z,hz,rfl⟩
    rw [src] at one
    rw [dst] at two
    exact ⟨one,two⟩)
  let _ := finite.fintype
  let e := (Fintype.equivFin μ.support).symm
  rw [mean_gap,mean_gap,MarkedMass.mean_map μ e Prod.fst src.symm,
    MarkedMass.mean_map μ e Prod.snd dst.symm]
  refine le_trans ?_ (add_le_add le_rfl (cost e))
  unfold MarkedMass.mean
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm,← mul_add]
  obtain ⟨c⟩ := localCheck (e i).val (e i).property
  exact mul_le_mul_of_nonneg_left (c.lower (nonneg _ (e i).property)) ENNReal.toReal_nonneg

/-- Uniform local error can be used directly, without any support-size
or per-transcript loss. -/
theorem uniform_lower (μ : PMF (Option (Position C P n) × Option (Position B P n)))
    (src : μ.map Prod.fst = run C P n live) (dst : μ.map Prod.snd = run B P n live)
    (nonneg : 0 ≤ err)
    (localCheck : ∀ z ∈ μ.support, Nonempty
      (CrossCheck P n (endTest C P n z.1) (endTest B P n z.2) scale err)) :
    scale * (test C P n live).signedGap P n ≤ (test B P n live).signedGap P n + err := by
  apply joint_lower μ src dst (fun _ => err) (fun _ _ => nonneg) localCheck
  intro k e
  rw [MarkedMass.mean,← Finset.sum_mul,ProverResponseLaw.prefixWeight_sum,one_mul]

end Histories

section Tables

open UniformWordMachine
open private OwfCommit.SemanticUniformity.instructionCode
  OwfCommit.SemanticUniformity.instructionCode_injective from OwfCommit.Model.SemanticUniformity

private instance {S L : Type} [Finite S] [Finite L] : Finite (Instruction S L) :=
  Finite.of_injective OwfCommit.SemanticUniformity.instructionCode
    OwfCommit.SemanticUniformity.instructionCode_injective

/-- The cap controls the finite description only. The number of executed
steps may grow polynomially with the input length. -/
def Fits (cap : ℕ) (m : Machine) : Prop :=
  m.program.extraStacks ≤ cap ∧ m.program.extraLabels ≤ cap ∧
    m.coefficient ≤ cap ∧ m.degree ≤ cap

private abbrev TableCode (cap : ℕ) :=
  (Σ s l : Fin (cap+1), Fin (l.val+1) → Instruction (Fin (s.val+1)) (Fin (l.val+1))) ×
    Fin (cap+1) × Fin (cap+1)

private def unpack {cap : ℕ} (code : TableCode cap) : Machine :=
  ⟨⟨code.1.1.val,code.1.2.1.val,Vector.ofFn code.1.2.2⟩,code.2.1.val,code.2.2.val⟩

theorem finite_tables (cap : ℕ) : Finite {m : Machine // Fits cap m} := by
  let pack (x : {m : Machine // Fits cap m}) : TableCode cap :=
    ⟨⟨⟨x.val.program.extraStacks,Nat.lt_succ_of_le x.property.1⟩,
      ⟨x.val.program.extraLabels,Nat.lt_succ_of_le x.property.2.1⟩,
      fun i => x.val.program.table[i.val]'i.isLt⟩,
      ⟨x.val.coefficient,Nat.lt_succ_of_le x.property.2.2.1⟩,
      ⟨x.val.degree,Nat.lt_succ_of_le x.property.2.2.2⟩⟩
  have decode (x : {m : Machine // Fits cap m}) : unpack (pack x) = x.val := by
    rcases x with ⟨⟨⟨s,l,v⟩,c,d⟩,h⟩
    have eq : Vector.ofFn (fun i : Fin (l+1) => v[i.val]'i.isLt) = v := by
      apply Vector.ext
      intro i hi
      simp
    exact congrArg (fun w => (⟨⟨s,l,w⟩,c,d⟩ : Machine)) eq
  apply Finite.of_injective pack
  intro a b h
  exact Subtype.ext ((decode a).symm.trans ((congrArg unpack h).trans (decode b)))

end Tables

/-- Only the measured classical commit histories have to be coupled.
The cross check concerns the two actual, conditional quantum outputs. -/
def Compatible (C B : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)
    (scale err : ℝ) : Prop :=
  ∃ μ : PMF (Option (Position C P n) × Option (Position B P n)),
    μ.map Prod.fst = run C P n live ∧ μ.map Prod.snd = run B P n live ∧
    ∀ z ∈ μ.support, Nonempty (CrossCheck P n (endTest C P n z.1) (endTest B P n z.2) scale err)

section Fixed

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
  (J : Interpreter) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
local notation "wire" => PublicTheorem.protocol key f
local notation "stopping" => UniformPublicStop.live key f wire
local notation "reference" => NPStreamReduction.expectedGap D U gens lengths key f

/-- A bound on the finite description of each eligible code permits
arbitrary code selection at each length. No computable selection or
agreement of the two individual scores is required. -/
theorem fixed_of_finite (source : U.Program → ℕ → Circuit)
    (sourceGap : ∀ A m, (test (source A m) wire m (stopping m)).signedGap wire m = reference A m)
    (eligible : ℕ → J.Program → Prop) (finite : ∀ k, Finite {u : J.Program // eligible k u})
    (cover : ∀ A t, ∃ cap loss : ℕ, ∀ᶠ m in atTop, ∃ u : J.Program, eligible cap u ∧
      Compatible (source A m) (J.circuit wire u m) wire m (stopping m)
        (inversePower m loss) (inversePower m (loss+t+1))) :
    OpeningAdvantage.FrequentlyTransfers D U gens lengths J key f := by
  intro A t large
  obtain ⟨cap,loss,compiled⟩ := cover A t
  let _ := finite cap
  let measured := fun u : {u : J.Program // eligible cap u} => OpeningAdvantage.actualGap J key f u.val
  have pointwise : ∀ᶠ m in atTop, ∃ u, inversePower m loss * reference A m ≤
      measured u m + inversePower m (loss+t+1) := by
    filter_upwards [compiled] with m ok
    obtain ⟨u,fit,μ,src,dst,check⟩ := ok
    refine ⟨⟨u,fit⟩,?_⟩
    rw [← sourceGap A m]
    exact uniform_lower μ src dst (by unfold inversePower; positivity) check
  obtain ⟨u,gaps⟩ := select (reference A) measured t loss large pointwise
  exact ⟨u.val,loss+t+1,gaps⟩

end Fixed

end
end OwfCommit.OpeningFramingTransfer
