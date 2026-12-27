import OwfCommit.Arguments.Provers.BinarySender
import OwfCommit.OneWayness.InverterGateError

/-! Approximate opening gates are tested by the original public verifier
and by either choice of the collapse challenge. -/
namespace OwfCommit.NPApproximateOpening

open Matrix ClassicalInteraction ProverInstruments NativeSenderOpening
open EdgeDephasing ResponseMeasurement NPLocalOpening InverterGateError
open scoped Classical ComplexOrder ENNReal

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.ResponseMeasurement.proj_star OwfCommit.ResponseMeasurement.proj_sq
  OwfCommit.ResponseMeasurement.proj_complement from OwfCommit.Quantum.ResponseMeasurement
open private OwfCommit.InverterGateError.effect_gap from OwfCommit.OneWayness.InverterGateError

private def sector {d : ℕ} (valid bit : Fin d → Bool) (measure b : Bool) (i : Fin d) : Bool :=
  valid i && ((if measure then bit i else false) == b)

private abbrev projector {d : ℕ} (valid bit : Fin d → Bool) (measure b : Bool) : Operator d :=
  selectionProjector (sector valid bit measure b)

private def effectBefore {d : ℕ} (E : Operator d) (valid bit : Fin d → Bool) (measure : Bool) : Operator d :=
  ∑ b : Bool, (projector valid bit measure b)ᴴ * E * projector valid bit measure b

private theorem projectors_complete {d : ℕ} (valid bit : Fin d → Bool) (measure : Bool) :
    (∑ b : Bool, (projector valid bit measure b)ᴴ * projector valid bit measure b) =
      selectionProjector valid := by
  simp only [OwfCommit.ResponseMeasurement.proj_star,OwfCommit.ResponseMeasurement.proj_sq,Fintype.sum_bool]
  ext i j : 1
  by_cases eq : i = j
  · subst j
    cases measure <;> cases hi : valid i <;> cases hb : bit i <;> simp [selectionProjector,sector,hi,hb]
  · simp [selectionProjector,eq]

private theorem effectBefore_pos {d : ℕ} {E : Operator d} (hE : E.PosSemidef)
    (valid bit : Fin d → Bool) (measure : Bool) : (effectBefore E valid bit measure).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => hE.conjTranspose_mul_mul_same _

private theorem effectBefore_compl {d : ℕ} {E : Operator d} (hE : (1-E).PosSemidef)
    (valid bit : Fin d → Bool) (measure : Bool) : (1-effectBefore E valid bit measure).PosSemidef := by
  have eq : effectBefore (1-E) valid bit measure = selectionProjector valid - effectBefore E valid bit measure := by
    simp only [effectBefore,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib,
      projectors_complete]
  have sum := (OwfCommit.ResponseMeasurement.proj_complement valid).add
    (effectBefore_pos hE valid bit measure)
  rw [eq,sub_add_sub_cancel] at sum
  exact sum

private theorem screened_sectors {d : ℕ} (valid bit : Fin d → Bool) (measure : Bool) (ρ : Operator d) :
    screened valid bit measure ρ = ∑ b : Bool, selection (sector valid bit measure b) ρ := by
  ext i j : 1
  cases measure <;> cases hi : valid i <;> cases hj : valid j <;> cases bi : bit i <;> cases bj : bit j <;>
    simp [screened,sector,selection,XorHybrid.dephase,hi,hj,bi,bj]

private theorem arm_trace {d : ℕ} (E : Operator d) (valid bit : Fin d → Bool) (measure : Bool) (ρ : Operator d) :
    armScore E valid bit measure ρ = (effectBefore E valid bit measure * ρ).trace.re := by
  rw [armScore,screened_sectors,effectBefore,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
  simp_rw [selection_eq_conjugation]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  simpa only [Matrix.mul_assoc] using
    Matrix.trace_mul_cycle (E * projector valid bit measure b) ρ (projector valid bit measure b)ᴴ

private theorem screened_pos {d : ℕ} (valid bit : Fin d → Bool) (measure : Bool)
    {ρ : Operator d} (hρ : ρ.PosSemidef) : (screened valid bit measure ρ).PosSemidef := by
  cases measure
  · exact selection_pos _ hρ
  · exact dephase_pos _ (selection_pos _ hρ)

private theorem screened_trace {d : ℕ} (valid bit : Fin d → Bool) (measure : Bool)
    {ρ : Operator d} (hρ : ρ.PosSemidef) : (screened valid bit measure ρ).trace.re ≤ ρ.trace.re := by
  cases measure
  · exact selection_trace_le _ hρ
  · change (XorHybrid.dephase bit (selection valid ρ)).trace.re ≤ ρ.trace.re
    rw [dephase_trace]
    exact selection_trace_le _ hρ

/-- A measurement implementation compares its accepting POVM effect on
arbitrary inputs before any verification projection. -/
def ReadoutError {d : ℕ} (ideal actual : Operator d) (ε : ℝ) : Prop :=
  ∀ p : State d, |(ideal * p.density).trace.re - (actual * p.density).trace.re| ≤ ε

theorem ReadoutError.ofChannel {d e : ℕ} (G : PairedChannel d e) (observed : Operator e)
    (pos : observed.PosSemidef) (comp : (1-observed).PosSemidef) :
    ReadoutError (G.ideal.pullback observed) (G.actual.pullback observed) G.error := by
  intro p
  have h := (OwfCommit.InverterGateError.effect_gap (evolve G.ideal p) (evolve G.actual p) observed pos comp).trans
    (G.localError p)
  change |(observed * G.ideal.apply p.density).trace.re - (observed * G.actual.apply p.density).trace.re| ≤ G.error at h
  rwa [G.ideal.trace_dual,G.actual.trace_dual] at h

private theorem subnormalized {d : ℕ} {E F : Operator d} {ε : ℝ}
    (h : ReadoutError E F ε) (nonneg : 0 ≤ ε) (ρ : Operator d)
    (pos : ρ.PosSemidef) (trace : ρ.trace.re ≤ 1) :
    |(E * ρ).trace.re - (F * ρ).trace.re| ≤ ε := by
  have realTrace : ρ.trace = (ρ.trace.re : ℂ) :=
    Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp pos.trace_nonneg).2.symm)
  by_cases empty : ρ.trace.re = 0
  · have zero := pos.trace_eq_zero_iff.mp (by rw [realTrace,empty,Complex.ofReal_zero])
    simpa [zero] using nonneg
  · let m := ρ.trace.re
    have hm : m ≠ 0 := empty
    have positive : 0 ≤ m := (Complex.nonneg_iff.mp pos.trace_nonneg).1
    have unit : (m⁻¹ • ρ).trace = 1 := by
      rw [Matrix.trace_smul,Complex.real_smul,realTrace,← Complex.ofReal_mul,inv_mul_cancel₀ hm]
      rfl
    let scaled : State d := ⟨m⁻¹ • ρ,pos.smul (inv_nonneg.mpr positive),unit⟩
    have approx := h scaled
    have scale (T : Operator d) : (T * scaled.density).trace.re = m⁻¹ * (T * ρ).trace.re := by
      change (T * (m⁻¹ • ρ)).trace.re = _
      simp [Matrix.trace_smul,Complex.real_smul]
    rw [scale E,scale F,← mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr positive)] at approx
    calc
      _ = m * (m⁻¹ * |(E * ρ).trace.re - (F * ρ).trace.re|) := by rw [← mul_assoc,mul_inv_cancel₀ hm,one_mul]
      _ ≤ m*ε := mul_le_mul_of_nonneg_left approx positive
      _ ≤ ε := by simpa only [one_mul] using mul_le_mul_of_nonneg_right trace nonneg

theorem arm_error {d : ℕ} (E F : Operator d) (valid bit : Fin d → Bool) (measure : Bool)
    (p q : State d) (pos : E.PosSemidef) (comp : (1-E).PosSemidef)
    (ε : ℝ) (nonneg : 0 ≤ ε) (read : ReadoutError E F ε) :
    |armScore E valid bit measure p.density - armScore F valid bit measure q.density| ≤ distance p q + ε := by
  have localState := OwfCommit.InverterGateError.effect_gap p q (effectBefore E valid bit measure)
    (effectBefore_pos pos _ _ _) (effectBefore_compl comp _ _ _)
  rw [← arm_trace,← arm_trace] at localState
  let screenedState := screened valid bit measure q.density
  have unit : screenedState.trace.re ≤ 1 := by
    have h := screened_trace valid bit measure q.positive
    rwa [q.normalized,Complex.one_re] at h
  have localRead := subnormalized read nonneg screenedState (screened_pos valid bit measure q.positive) unit
  exact (abs_sub_le _ (armScore E valid bit measure q.density) _).trans (add_le_add localState localRead)

/-- The actual registered circuit supplies its labels and commit sender.
Only its opening channel and its Boolean readout can differ here. -/
structure OpeningCode (B : Circuit) where
  prepare : Transcript → B.Control → PairedChannel B.memory B.output
  actualPrepare : ∀ t c, (prepare t c).actual = B.prepare t c
  readout : Transcript → B.Control → Instrument Bool B.output
  readError : ℝ
  nonnegative : 0 ≤ readError
  localRead : ∀ t c, ReadoutError (readEffect (readout t c) true)
    (readEffect (B.distinguish t c) true) readError

namespace OpeningCode

variable {B : Circuit} (L : OpeningCode B) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

def ideal : Circuit := { B with prepare := fun t c => (L.prepare t c).ideal, distinguish := L.readout }

def position (p : Position B P n) : Position L.ideal P n := ⟨p.tape,p.transcript,p.control,p.state⟩

open PrefixExecution

theorem prefix_run (k : ℕ) :
    (process L.ideal P n live).run k = ((process B P n live).run k).map (Option.map (L.position P n)) := by
  induction k with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    rfl
  | succ k ih =>
    rw [Process.run,Process.run,ih,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | p
    · simp [Function.comp_apply,Process.advance,PMF.pure_map]
    · simp only [Function.comp_apply,Process.advance,process,PMF.map_comp]
      apply congrArg (PMF.map · _)
      funext out
      rcases out with _ | ⟨word,c,ρ⟩
      · rfl
      · simp [Function.comp_apply,position,reply,exchange,apply_ite]

theorem local_error (b : Bool) (p : Position B P n) :
    |OpeningMixture.score (localTest L.ideal P n (L.position P n p)) P n b -
      OpeningMixture.score (localTest B P n p) P n b| ≤ (L.prepare p.transcript p.control).error + L.readError := by
  rw [← openingTest_score,← openingTest_score]
  let g := L.prepare p.transcript p.control
  let a := L.readout p.transcript p.control
  let z := B.distinguish p.transcript p.control
  let labels := B.bit p.transcript p.control
  let valid := fun i => P.verify n p.transcript (labels i) (B.witness p.transcript p.control i)
  change |armScore (readEffect a true) valid labels b (g.ideal.apply p.state.density) -
      armScore (readEffect z true) valid labels b ((B.prepare p.transcript p.control).apply p.state.density)| ≤ _
  rw [← L.actualPrepare]
  exact (arm_error _ _ valid labels b (evolve g.ideal p.state) (evolve g.actual p.state)
    (readEffect_pos _ true) (readEffect_le_one _) _ L.nonnegative (L.localRead _ _)).trans
      (add_le_add (g.localError p.state) le_rfl)

theorem score_error (ε : ℝ) (nonneg : 0 ≤ ε)
    (bounds : ∀ t c, (L.prepare t c).error + L.readError ≤ ε) (b : Bool) :
    |OpeningMixture.score (test L.ideal P n live) P n b - OpeningMixture.score (test B P n live) P n b| ≤ ε := by
  rw [NativeSenderOpening.score_test,NativeSenderOpening.score_test]
  let μ := NativeSenderOpening.run B P n live
  let e := index B P n live
  change |MarkedMass.mean _ (index L.ideal P n live) (fun o => OpeningMixture.score (endTest L.ideal P n o) P n b) -
    MarkedMass.mean μ e (fun o => OpeningMixture.score (endTest B P n o) P n b)| ≤ ε
  rw [MarkedMass.mean_map μ e _ (L.prefix_run P n live (P.rounds n))]
  unfold MarkedMass.mean
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |ProverResponseLaw.prefixWeight μ e i *
      OpeningMixture.score (endTest L.ideal P n ((e i).val.map (L.position P n))) P n b -
        ProverResponseLaw.prefixWeight μ e i * OpeningMixture.score (endTest B P n (e i).val) P n b| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ProverResponseLaw.prefixWeight μ e i * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ ProverResponseLaw.prefixWeight μ e i from ENNReal.toReal_nonneg)]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      rcases o : (e i).val with _ | p
      · simpa [endTest,OpeningMixture.score] using nonneg
      · exact (L.local_error P n b p).trans (bounds p.transcript p.control)
    _ = ε := by rw [← Finset.sum_mul,ProverResponseLaw.prefixWeight_sum,one_mul]

end OpeningCode

section BinarySender

open ArgumentReduction Filter PublicModelAsymptotic
open private OwfCommit.NPPrecisionSoundness.gap_error_of_scores OwfCommit.NPPrecisionSoundness.absorb_two
  from OwfCommit.Arguments.Provers.PrecisionSoundness

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C * (n+1)^k)
  (J : Interpreter) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

local notation "P" => PublicTheorem.protocol key f
local notation "live" => UniformPublicStop.live key f P

/-- One registered program at each fixed precision. Its classical opening
labels and commit sender implement the encoded ideal. The two physical
opening operations may have separate errors. -/
structure Compilation where
  widths : ∀ A n, NPEncodedProgram.Widths (U.Control A n)
  workspace : ∀ A n, NPBinarySender.Workspace U gens A n
  program : U.Program → ℕ → J.Program
  bounds : ∀ A, ∀ᶠ n in atTop, NPEncodedProgram.Bounds U D gens key f A n (widths A n)
  reached : ∀ A, ∀ᶠ n in atTop, NPBinarySender.ReachedFits U D gens lengths key f A n
    (widths A n) (workspace A n)
  operations : ∀ A precision, ∀ᶠ n in atTop,
    ∃ code : OpeningCode (J.circuit P (program A precision) n),
      Nonempty (NativeSenderEncoding.Encoding
        (NPBinarySender.circuit U D gens lengths key f A n (widths A n) (workspace A n)) code.ideal) ∧
      ∀ t c, (code.prepare t c).error + code.readError ≤ inversePower n precision

theorem Compilation.signed_error (L : Compilation D U gens lengths J key f) (A : U.Program) (p : ℕ) :
    ∀ᶠ n in atTop, |NPStreamReduction.expectedGap D U gens lengths key f A n -
      (test (J.circuit P (L.program A p) n) P n (live n)).signedGap P n| ≤ 2 * inversePower n p := by
  filter_upwards [L.bounds A,L.reached A,L.operations A p] with n widths fits operations
  obtain ⟨code,⟨encoded⟩,localCosts⟩ := operations
  have actual := NPBinarySender.gap U D gens lengths key f A n _ _ widths fits
  rw [← actual,← encoded.gap P n (live n)]
  exact OwfCommit.NPPrecisionSoundness.gap_error_of_scores P n _ _ _
    (code.score_error P n (live n) (inversePower n p) (inverse_pos n p).le localCosts)

def Compilation.realization (L : Compilation D U gens lengths J key f) :
    NPPrecisionSoundness.Realization D U gens lengths J key f := by
  apply NPStreamReduction.realization D U gens lengths key f J (fun A t => L.program A (t+1))
  intro A t
  filter_upwards [L.signed_error D U gens lengths J key f A (t+1),eventually_ge_atTop 1] with n error hn
  have small := error.trans (OwfCommit.NPPrecisionSoundness.absorb_two hn (k := t))
  let x := NPStreamReduction.expectedGap D U gens lengths key f A n
  let y := (test (J.circuit P (L.program A (t+1)) n) P n (live n)).signedGap P n
  have triangle : |x| ≤ |x-y| + |y| := by simpa only [sub_zero] using abs_sub_le x y 0
  change |x-y| ≤ inversePower n t at small
  exact triangle.trans (by change |x-y| + |y| ≤ |y| + inversePower n t; linarith only [small])

end BinarySender

end
end OwfCommit.NPApproximateOpening
