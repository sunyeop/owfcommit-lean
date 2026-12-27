import OwfCommit.Binding.NativeTerminalLaw
import OwfCommit.Quantum.PurifiedReadoutLaw

/-! Read the recorded terminal unitary on its actual stopped input. When
its two saved-bit slices implement the same physical reflection and valid
checks, their Born weights give the compiler's reflected transition. -/
namespace OwfCommit.NativeTerminalReflection

open ClassicalInteraction CompilerTarget Matrix RewindCircuit SourceRootReadout
open RecorderArgument RecorderInstrument RecorderMarginals
open scoped Classical ComplexOrder ENNReal InnerProductSpace Kronecker
noncomputable section

variable {d r : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

abbrev prepared (ρ : JointOperator d r) (positive : ρ.PosSemidef) : OpeningSpace (d*d) :=
  purify (reduced ρ) (reduced_pos ρ positive)

abbrev basisTrial (U : Matrix.unitaryGroup (Fin d) ℂ) (read : Fin d → Y) : Instrument Y d :=
  preparedRead U (GroupedRepair.measure U read)

abbrev pullback (U : Matrix.unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (keep : Y → Bool) : Operator d :=
  GroupedRepair.projector U (keep ∘ read) true

theorem event_mass (U : Matrix.unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (keep : Y → Bool)
    (ρ : JointOperator d r) (positive : ρ.PosSemidef) :
    (∑ y, if keep y then ((basisTrial U read).branch y ρ).trace.re else 0) =
      ‖clm (extend d (pullback U read keep)) (prepared ρ positive)‖^2 := by
  have fiber := congrArg Complex.re (GroupedRepair.fiber_trace U read keep true ρ)
  rw [norm_purified_action, ← PurifiedReadoutLaw.reduced_initialize, PurifiedReadoutLaw.reduced_trace]
  have branch : (GroupedRepair.measure U (keep ∘ read)).branch true ρ =
      PurifiedReadoutLaw.initializedDensity (pullback U read keep) ρ := GroupedRepair.measure_branch ..
  rw [branch, Complex.re_sum] at fiber
  refine (Finset.sum_congr rfl fun y _ => ?_).trans fiber.symm
  by_cases hy : keep y = true <;> simp [hy, preparedRead_trace]

/- The selected fine event is partitioned by the original measured bit.
This bit can also be recovered as the complement of the final verified bit. -/
def sector (keep tag : Y → Bool) (b : Bool) (y : Y) : Bool := keep y && (tag y == b)

theorem partition_mass (U : Matrix.unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (keep tag : Y → Bool)
    (ρ : JointOperator d r) (positive : ρ.PosSemidef) :
    (∑ y, if keep y then ((basisTrial U read).branch y ρ).trace.re else 0) =
      ∑ b : Bool, ‖clm (extend d (pullback U read (sector keep tag b))) (prepared ρ positive)‖^2 := by
  simp_rw [← event_mass U read _ ρ positive]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool]
  cases hk : keep y <;> cases ht : tag y <;> simp [sector,hk,ht]

/-- Compare gates at the same prepared state. The first projection reads
the initial verified bit, `reflect` is the supplied physical reflection,
and the final projection verifies the opposite bit. The terminal unitary
routes this branch into the fine readout, up to an isometric relabeling. -/
structure Gates (H : ReflectedHistory) (amplitude : ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (read : Fin d → Y) (keep : Y → Bool) (ρ : JointOperator d r) (positive : ρ.PosSemidef) where
  embed : OpeningSpace H.dim →ₗᵢ[ℂ] OpeningSpace (d*d)
  prepare : Operator d
  project : Bool → Operator d
  reflect : Operator d
  tag : Y → Bool
  relabel : Bool → OpeningSpace (d*d) →ₗᵢ[ℂ] OpeningSpace (d*d)
  input : ∀ b, clm (extend d (project b * prepare)) (prepared ρ positive) = amplitude • embed (H.state b)
  reflection : ∀ v, clm (extend d reflect) (embed v) = embed (-(H.accept.reflection v))
  verify : ∀ b v, clm (extend d (project b)) (embed v) = embed ((H.valid b).starProjection v)
  route : ∀ b, clm (extend d (pullback U read (sector keep tag b))) (prepared ρ positive) =
    relabel b (clm (extend d (project (!b) * reflect * (project b * prepare))) (prepared ρ positive))

theorem Gates.mass {H : ReflectedHistory} {amplitude : ℂ} {U : Matrix.unitaryGroup (Fin d) ℂ}
    {read : Fin d → Y} {keep : Y → Bool} {ρ : JointOperator d r} {positive : ρ.PosSemidef}
    (D : Gates H amplitude U read keep ρ positive) :
    (∑ y, if keep y then ((basisTrial U read).branch y ρ).trace.re else 0) = ‖amplitude‖^2 * H.transition := by
  rw [partition_mass U read keep D.tag ρ positive]
  calc
    _ = ∑ b : Bool, ‖amplitude‖^2 * ‖H.opposite b‖^2 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [D.route b, (D.relabel b).norm_map]
      rw [extend_mul, clm_mul, ContinuousLinearMap.comp_apply,
        extend_mul d (D.project (!b)) D.reflect, clm_mul, ContinuousLinearMap.comp_apply]
      rw [D.input b, map_smul, D.reflection, map_smul, D.verify, norm_smul, D.embed.norm_map,
        ReflectedHistory.opposite, mul_pow]
    _ = _ := by simp only [Fintype.sum_bool, ReflectedHistory.transition, mul_add, add_comm]

/-- A readout event of a normalized physical trial is a Bernoulli event
with the measured reflected mass recovered from the supplied gate slices. -/
theorem Gates.probability {H : ReflectedHistory} {amplitude : ℂ} {U : Matrix.unitaryGroup (Fin d) ℂ}
    {read : Fin d → Y} {keep : Y → Bool} {ρ : JointOperator d r} {positive : ρ.PosSemidef}
    (D : Gates H amplitude U read keep ρ positive) (normalized : ρ.trace = 1) :
    ((PurifiedReadoutLaw.law (basisTrial U read) ρ positive normalized).map keep) true =
      ENNReal.ofReal (‖amplitude‖^2 * H.transition) := by
  rw [PMF.map_apply, tsum_fintype, ← D.mass,
    ENNReal.ofReal_sum_of_nonneg (fun y _ => by
      split
      · exact (Complex.nonneg_iff.mp ((basisTrial U read).branch_pos y positive).trace_nonneg).1
      · exact le_rfl)]
  apply Finset.sum_congr rfl
  intro y _
  cases keep y <;> simp [PurifiedReadoutLaw.law, PMF.ofFintype_apply]

omit [DecidableEq Y] in
private theorem option_pmf_eq {Z : Type} [Fintype Z] {p q : PMF (Option Z)}
    (someEq : ∀ z, p (some z) = q (some z)) : p = q := by
  apply PMF.ext
  rintro (_ | z)
  · have hp := SourceRepairCost.expectation_const p 1
    have hq := SourceRepairCost.expectation_const q 1
    simp only [SourceRepairCost.expectation, Fintype.sum_option, mul_one, someEq] at hp hq
    apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top none) (q.apply_ne_top none)).mp
    linarith
  · exact someEq z

/-- The terminal route is a classical function of the fine instrument's
actual outcome. The gate certificate accounts for a single routed label. -/
theorem Gates.routed {Z : Type} [DecidableEq Z] (route : Y → Option Z) (z : Z)
    {H : ReflectedHistory} {amplitude : ℂ} {U : Matrix.unitaryGroup (Fin d) ℂ}
    {read : Fin d → Y} {ρ : JointOperator d r} {positive : ρ.PosSemidef}
    (D : Gates H amplitude U read (fun y => decide (route y = some z)) ρ positive)
    (normalized : ρ.trace = 1) :
    ((PurifiedReadoutLaw.law (basisTrial U read) ρ positive normalized).map route) (some z) =
      ENNReal.ofReal (‖amplitude‖^2 * H.transition) := by
  refine (Eq.trans ?_ (D.probability normalized))
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro y
  by_cases same : route y = some z
  · simp [same]
  · simp [same,Ne.symm same]

section Continuation

open NativeTerminalTrial
variable {n C W : ℕ} {Key : Type} [Fintype Key] {hash : Key → Bits n → Message}
  {P : Program hash C W}

/-- Fix the copy and recorded prefix before drawing the key. The physical
terminal gate may generate the key and suffix coherently inside its own
workspace. Each successful routed slice certifies the corresponding
weighted preparation and reflection gates. -/
theorem keyed_continuation (fair : NativeTrialCoupling.FairBranch P) (keys : PMF Key)
    (i : Fin C) (pre : Fin P.prefixes)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (route : Y → Option (Key × Fin P.suffixes))
    (ρ : JointOperator d r) (positive : ρ.PosSemidef) (normalized : ρ.trace = 1)
    (rows : ∀ k j, ∃ amplitude : ℂ, ‖amplitude‖^2 = (keys k * fair.suffix i pre k false j).toReal ∧
      Nonempty (Gates (NativeTrialCoupling.history P i (pre,k,j)) amplitude U read
        (fun y => decide (route y = some (k,j))) ρ positive)) :
    ((PurifiedReadoutLaw.law (basisTrial U read) ρ positive normalized).map
      (fun y => (route y).map (fun z => (i,pre,z.1,z.2)))) =
      keys.bind (fun k => continuationLaw fair (i,pre,k)) := by
  apply option_pmf_eq
  rintro ⟨i',p',k,j⟩
  by_cases same : i'=i ∧ p'=pre
  · obtain ⟨sameCopy,samePrefix⟩ := same
    subst i'
    subst p'
    obtain ⟨amplitude,normSq,⟨D⟩⟩ := rows k j
    have mapRoute : ((PurifiedReadoutLaw.law (basisTrial U read) ρ positive normalized).map
        (fun y => (route y).map (fun z => (i,pre,z.1,z.2)))) (some (i,pre,k,j)) =
        ((PurifiedReadoutLaw.law (basisTrial U read) ρ positive normalized).map route) (some (k,j)) := by
      rw [PMF.map_apply, PMF.map_apply]
      apply tsum_congr
      intro y
      cases route y <;> simp [Prod.ext_iff]
    rw [mapRoute, D.routed route (k,j) normalized, normSq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (keys.apply_ne_top k) ((fair.suffix i pre k false).apply_ne_top j)),
      PMF.bind_apply, tsum_fintype]
    simp only [continuation_apply, Prod.mk.injEq, true_and, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]
  · rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
    refine (Finset.sum_eq_zero fun y _ => ?_).trans (Finset.sum_eq_zero fun k' _ => ?_).symm
    · cases route y with
      | none => simp
      | some z =>
          have diff : (i',p',k,j) ≠ (i,pre,z.1,z.2) := fun eq => same
            ⟨congrArg Prod.fst eq,congrArg (fun x => x.2.1) eq⟩
          simp [diff]
    · rw [continuation_apply]
      have diff : (i,pre,k') ≠ (i',p',k) := fun eq => same
        ⟨(congrArg Prod.fst eq).symm,(congrArg (fun x => x.2.1) eq).symm⟩
      simp [diff]

end Continuation

section Stopped

variable {M : Machines} {W : ℕ} [NeZero W] (E : Execution M)

abbrev Stop (M : Machines) (W : ℕ) :=
  Fin M.T × M.Label × StoppedOutcome (Fin M.roots) (Fin M.values) (Fin M.labels) W

def stopped (E : Execution M) (a : Stop M W) : JointOperator M.dim M.reference :=
  ((E.plan a.2.1).liveStopped W).branch a.2.2 (E.Q.block a.1 a.2.1)

theorem stopped_pos (a : Stop M W) : (stopped E a).PosSemidef :=
  ((E.plan a.2.1).liveStopped W).branch_pos _ (E.Q.block_pos _ _)

def outcome (a : Stop M W) (x : Option (Fin M.witnesses)) : NativeTerminalTrial.Outcome M W :=
  (a.1,a.2.1,⟨a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2,x⟩)

theorem block_eq (a : Stop M W) (x : Option (Fin M.witnesses)) :
    NativeTerminalTrial.block E (outcome a x) = (E.fine a.2.1 a.2.2.1).branch x (stopped E a) := by
  rcases a with ⟨t,c,ω,j,h,e⟩
  simp only [outcome, NativeTerminalTrial.block, Plan.lookaheadFine_branch, stopped, Plan.liveStopped_branch,
    Plan.liveStoppedAt_branch, InstrumentComposition.branch_smul]

theorem stopped_marginal (a : Stop M W) :
    (∑ x, NativeTerminalTrial.weight E (outcome a x)) = (stopped E a).trace.re / M.T := by
  simp only [NativeTerminalTrial.weight, block_eq, ← Finset.sum_div, ← Complex.re_sum,
    Instrument.sum_branch_trace]

def conditioned (a : Stop M W) : JointOperator M.dim M.reference :=
  (stopped E a).trace.re⁻¹ • stopped E a

theorem conditioned_pos (a : Stop M W) : (conditioned E a).PosSemidef := by
  change ((↑((stopped E a).trace.re⁻¹) : ℂ) • stopped E a).PosSemidef
  have nonneg := (Complex.nonneg_iff.mp (stopped_pos E a).trace_nonneg).1
  exact (stopped_pos E a).smul (Complex.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr nonneg, by simp⟩)

private theorem conditioned_trace (a : Stop M W) (live : 0 < (stopped E a).trace.re) :
    (conditioned E a).trace = 1 := by
  let m := (stopped E a).trace.re
  have trace : (stopped E a).trace = (m : ℂ) :=
    Complex.ext (by simp [m]) (by simp [(Complex.nonneg_iff.mp (stopped_pos E a).trace_nonneg).2])
  change (m⁻¹ • stopped E a).trace = 1
  rw [Matrix.trace_smul, Complex.real_smul, trace, ← Complex.ofReal_mul, inv_mul_cancel₀ live.ne']
  rfl

/-- Actual fine witness read on a positive stopped history, conditioned
only on reaching that history. The failure label remains an outcome. -/
def conditionedFineLaw (a : Stop M W) (live : 0 < (stopped E a).trace.re) :
    PMF (Option (Fin M.witnesses)) :=
  PurifiedReadoutLaw.law (E.fine a.2.1 a.2.2.1) (conditioned E a)
    (conditioned_pos E a) (conditioned_trace E a live)

theorem conditionedFineLaw_weight (a : Stop M W) (live : 0 < (stopped E a).trace.re)
    (x : Option (Fin M.witnesses)) : NativeTerminalTrial.weight E (outcome a x) =
      ((stopped E a).trace.re / M.T) * ((conditionedFineLaw E a live) x).toReal := by
  let I := E.fine a.2.1 a.2.2.1
  have nonneg : 0 ≤ (I.branch x (conditioned E a)).trace.re :=
    (Complex.nonneg_iff.mp (I.branch_pos _ (conditioned_pos E a)).trace_nonneg).1
  rw [NativeTerminalTrial.weight, block_eq, conditionedFineLaw, PurifiedReadoutLaw.law,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal nonneg, conditioned, InstrumentComposition.branch_smul]
  simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  field_simp
  rfl

/-- Reflection gates can certify a single stopped recorder fiber without
asserting any comparison of the final compiler and recorder PMFs. -/
theorem stopped_mass (a : Stop M W) (keep : Option (Fin M.witnesses) → Bool) (H : ReflectedHistory)
    (amplitude : ℂ)
    (physical : Gates H amplitude (E.unitary (M.alive a.2.1) a.2.2.1) (E.read (M.alive a.2.1) a.2.2.1)
      keep (stopped E a) (stopped_pos E a)) :
    (∑ x, if keep x then NativeTerminalTrial.weight E (outcome a x) else 0) =
      (‖amplitude‖^2 * H.transition) / M.T := by
  calc
    _ = (∑ x, if keep x then ((E.fine a.2.1 a.2.2.1).branch x (stopped E a)).trace.re else 0) / M.T := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases keep x <;> simp [NativeTerminalTrial.weight, block_eq]
    _ = _ := congrArg (fun mass : ℝ => mass / M.T) physical.mass

end Stopped

end
end OwfCommit.NativeTerminalReflection
