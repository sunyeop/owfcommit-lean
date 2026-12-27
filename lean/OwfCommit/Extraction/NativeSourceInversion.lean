import OwfCommit.Extraction.SourceExtraction
import OwfCommit.Extraction.NativeSourcePair
import OwfCommit.Commitment.MainTheorem

/-! Return rows for the implemented CHV terminal call. The physical readout
checks the label and validity; heaviness and fingerprint positivity score those
same rows only in the analysis. -/
namespace OwfCommit.NativeSourceInversion

open TerminalWitness
open scoped Classical ENNReal

noncomputable section

private theorem eventMass_by_output {I W : Type} [Fintype I] [Fintype W]
    (out : I → W) (event : I → Prop) (keep : W → Prop) (ψ : State I) :
    eventMass (fun i => event i ∧ keep (out i)) ψ =
      ∑ w, if keep w then eventMass (fun i => event i ∧ out i = w) ψ else 0 := by
  classical
  unfold eventMass
  calc
    _ = ∑ i, ∑ w, if keep w ∧ event i ∧ out i = w then ‖ψ i‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (out i)]
      · by_cases he : event i <;> by_cases hk : keep (out i) <;> simp [he, hk]
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : keep w <;> simp [hw]

abbrev TerminalRecord (b : SourceTerminalBranch) :=
  Record (Fin b.indices) (Fin b.observations)

private def lastMatch (b : SourceTerminalBranch) (o : Fin b.outputs) : Prop :=
  (b.experiment.last o).valid = true ∧ b.experiment.label (b.experiment.last o).index = b.target

/-- The terminal returns a verified full witness from the matching endpoint.
    The first witness is read only if its label already matches. -/
def returnRow (b : SourceTerminalBranch) (rec : TerminalRecord b)
    (ψ : State (Fin b.inputs)) (w : Fin b.witnesses) : ℝ :=
  if rec.valid = true then
    if b.experiment.label rec.index = b.target then
      eventMass (fun i => (b.experiment.first i).witness = w) ψ
    else
      eventMass (fun o => lastMatch b o ∧ (b.experiment.last o).witness = w)
        (b.experiment.resume rec ψ)
  else 0

def returned (b : SourceTerminalBranch) (w : Fin b.witnesses) : ℝ :=
  ∑ rec : TerminalRecord b, returnRow b rec (recordState b.experiment.first b.experiment.observation rec b.state) w

theorem returned_nonneg (b : SourceTerminalBranch) (w : Fin b.witnesses) : 0 ≤ returned b w := by
  unfold returned returnRow eventMass
  apply Finset.sum_nonneg
  intro rec _
  split_ifs <;> positivity

private theorem record_trace (b : SourceTerminalBranch) :
    (∑ rec : TerminalRecord b,
      ‖recordState b.experiment.first b.experiment.observation rec b.state‖ ^ 2) = ‖b.state‖ ^ 2 := by
  calc
    _ = ∑ rec : TerminalRecord b,
        ∑ i : Fin b.inputs, if observe b.experiment.observation (b.experiment.first i) = rec then
          ‖b.state i‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro rec _
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : observe b.experiment.observation (b.experiment.first i) = rec <;>
        simp [recordState, h]
    _ = _ := by
      rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      simp

theorem returned_total (b : SourceTerminalBranch) : (∑ w, returned b w) ≤ ‖b.state‖ ^ 2 := by
  unfold returned
  rw [Finset.sum_comm, ← record_trace b]
  apply Finset.sum_le_sum
  intro rec _
  let ψ := recordState b.experiment.first b.experiment.observation rec b.state
  change (∑ w, returnRow b rec ψ w) ≤ ‖ψ‖ ^ 2
  by_cases hv : rec.valid = true
  · by_cases hm : b.experiment.label rec.index = b.target
    · simp only [returnRow, hv, hm, ite_true, fullWitnessMass, le_refl]
    · simp only [returnRow, hv, hm, ite_true, ite_false]
      have h := eventMass_by_output (fun o => (b.experiment.last o).witness) (lastMatch b)
        (fun _ => True) (b.experiment.resume rec ψ)
      simp only [and_true, ite_true] at h
      rw [← h]
      exact (eventMass_le _ _).trans_eq (by rw [LinearIsometry.norm_map])
  · simp [returnRow, hv]

/-- The analysis predicate filters the same returned witnesses without
    inserting a physical positivity or heavy-set test into the extractor. -/
theorem restricted_eq_returned (b : SourceTerminalBranch) (keep : Fin b.witnesses → Prop) :
    b.restricted keep = ∑ w,
      if b.experiment.good b.target (b.experiment.observation w) ∧ keep w then returned b w else 0 := by
  classical
  let e := b.experiment
  let pick (w : Fin b.witnesses) := e.good b.target (e.observation w) ∧ keep w
  have rearrange : (∑ w, if pick w then returned b w else 0) =
      ∑ rec : TerminalRecord b, ∑ w, if pick w then
        returnRow b rec (recordState e.first e.observation rec b.state) w else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : pick w <;> simp [returned, hw, e]
  change b.restricted keep = ∑ w, if pick w then returned b w else 0
  rw [rearrange]
  unfold SourceTerminalBranch.restricted
  apply Finset.sum_congr rfl
  intro rec _
  let ψ := recordState e.first e.observation rec b.state
  change (if rec.valid = true then
      if e.label rec.index = b.target then
        ∑ w, if pick w then eventMass (fun i => (e.first i).witness = w) ψ else 0
      else eventMass (fun o => ((e.last o).valid = true ∧ e.label (e.last o).index = b.target ∧
        e.good b.target (e.observation (e.last o).witness)) ∧ keep (e.last o).witness) (e.resume rec ψ)
    else 0) = ∑ w, if pick w then returnRow b rec ψ w else 0
  by_cases hv : rec.valid = true
  · by_cases hm : e.label rec.index = b.target
    · simp [returnRow, hv, hm, e]
    · have hm' : b.experiment.label rec.index ≠ b.target := hm
      simp only [returnRow, hv, hm, hm', ite_true, ite_false]
      simpa only [pick, e, lastMatch, and_assoc] using eventMass_by_output (fun o => (e.last o).witness)
        (lastMatch b) pick (e.resume rec ψ)
  · simp [returnRow, hv]

/-- Fully measured witness fields, read from the same terminal branches used
    by the CHV estimate. Discarding auxiliary fields sums their original rows. -/
structure DecodedFamily (X : Type) where
  terminal : SourceTerminalFamily
  decode : (j : Fin terminal.count) → Fin (terminal.branch j).witnesses → X

namespace DecodedFamily

variable {X : Type} [Fintype X] (D : DecodedFamily X)

def mass (x : X) : ℝ :=
  ∑ j, (D.terminal.branch j).weight *
    ∑ w, if D.decode j w = x then returned (D.terminal.branch j) w else 0

omit [Fintype X] in
theorem mass_nonneg (x : X) : 0 ≤ D.mass x := by
  unfold mass
  refine Finset.sum_nonneg fun j _ => mul_nonneg (D.terminal.branch j).weight_nonneg
    (Finset.sum_nonneg fun w _ => ?_)
  split
  · exact returned_nonneg _ _
  · exact le_rfl

theorem score_eq (event : X → Prop) :
    (∑ x, if event x then D.mass x else 0) = ∑ j, (D.terminal.branch j).weight *
      ∑ w, if event (D.decode j w) then returned (D.terminal.branch j) w else 0 := by
  classical
  calc
    _ = ∑ x, ∑ j, ∑ w, if event x ∧ D.decode j w = x then
          (D.terminal.branch j).weight * returned (D.terminal.branch j) w else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : event x <;> simp [mass, hx, Finset.mul_sum, mul_ite]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_eq_single (D.decode j w)]
      · by_cases hw : event (D.decode j w) <;> simp [hw]
      · intro x _ hx; simp [Ne.symm hx]
      · simp

theorem total : (∑ x, D.mass x) ≤ 1 := by
  have all := D.score_eq (fun _ => True)
  simp only [ite_true] at all
  rw [all]
  exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (returned_total (D.terminal.branch j)) (D.terminal.branch j).weight_nonneg).trans
    D.terminal.subnormalized

theorem restricted_eq_score (keep : (j : Fin D.terminal.count) → Fin (D.terminal.branch j).witnesses → Prop)
    (event : X → Prop)
    (agree : ∀ j w, 0 < (D.terminal.branch j).weight * returned (D.terminal.branch j) w →
      let b := D.terminal.branch j
      (b.experiment.good b.target (b.experiment.observation w) ∧ keep j w) ↔ event (D.decode j w)) :
    (∑ j, (D.terminal.branch j).weight * (D.terminal.branch j).restricted (keep j)) =
      ∑ x, if event x then D.mass x else 0 := by
  rw [D.score_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [restricted_eq_returned, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  let b := D.terminal.branch j
  rcases b.weight_nonneg.eq_or_lt with hw | hw
  · simp [← hw, b]
  · rcases (returned_nonneg b w).eq_or_lt with hz | hz
    · simp [← hz, b]
    · have hm := agree j w (mul_pos hw hz)
      dsimp only at hm
      by_cases he : event (D.decode j w)
      · simp [he, hm.mpr he]
      · have hnot : ¬ ((D.terminal.branch j).experiment.good (D.terminal.branch j).target
            ((D.terminal.branch j).experiment.observation w) ∧ keep j w) := fun h => he (hm.mp h)
        simp [he, hnot]

end DecodedFamily

structure Fingerprints (d range : ℕ) where
  experiment : FingerprintExperiment range
  value : Bits d ≃ Fin experiment.values

namespace Fingerprints

variable {d range : ℕ} (F : Fingerprints d range)

def bucket (heavy tagOk : Bits d → Prop) : Finset (Fin F.experiment.values) :=
  Finset.univ.filter fun y => heavy (F.value.symm y) ∧ tagOk (F.value.symm y)

def positive (heavy tagOk : Bits d → Prop) (y : Bits d) (g : Fin F.experiment.seeds) : Prop :=
  F.experiment.hash g (F.value y) ∈ (F.bucket heavy tagOk).image (F.experiment.hash g)

theorem mem_bucket (heavy tagOk : Bits d → Prop) (y : Fin F.experiment.values) :
    y ∈ F.bucket heavy tagOk ↔ heavy (F.value.symm y) ∧ tagOk (F.value.symm y) := by
  simp [bucket]

end Fingerprints

/-- A local terminal replay for one public target. The two endpoint circuits
    return the indicated preimage and seed. `fresh` is a row identity at the
    chosen endpoint, rather than a comparison of total success probabilities. -/
structure TargetReadout {n d range : ℕ} (f : Bits n → Bits d) (F : Fingerprints d range)
    (heavy tagOk : Bits d → Prop) where
  measured : DecodedFamily (Bits n × Fin F.experiment.seeds)
  good : ∀ j w, 0 < (measured.terminal.branch j).weight * returned (measured.terminal.branch j) w →
    let b := measured.terminal.branch j
    b.experiment.good b.target (b.experiment.observation w) ↔
      F.positive heavy tagOk (f (measured.decode j w).1) (measured.decode j w).2
  heavyClass : ∀ j w, 0 < (measured.terminal.branch j).weight * returned (measured.terminal.branch j) w →
    ((measured.terminal.branch j).heavy w ↔ heavy (f (measured.decode j w).1))
  verified : ∀ j w, 0 < (measured.terminal.branch j).weight * returned (measured.terminal.branch j) w →
    tagOk (f (measured.decode j w).1)
  fresh : ∀ x g, measured.mass (x,g) = F.experiment.seedMass g * ∑ g', measured.mass (x,g')

namespace TargetReadout

variable {n d range : ℕ} {f : Bits n → Bits d} {F : Fingerprints d range}
  {heavy tagOk : Bits d → Prop} (D : TargetReadout f F heavy tagOk)

def preimageMass (x : Bits n) : ℝ := ∑ g : Fin F.experiment.seeds, D.measured.mass (x,g)

theorem preimageMass_nonneg (x : Bits n) : 0 ≤ D.preimageMass x :=
  Finset.sum_nonneg fun g _ => D.measured.mass_nonneg (x,g)

theorem preimageMass_total : (∑ x, D.preimageMass x) ≤ 1 := by
  unfold preimageMass
  rw [← Fintype.sum_prod_type (fun x : Bits n × Fin F.experiment.seeds => D.measured.mass x)]
  exact D.measured.total

theorem light_eq : D.measured.terminal.lightMass = ∑ x,
    if ¬heavy (f x) then D.preimageMass x * F.experiment.positive (F.bucket heavy tagOk) (F.value (f x)) else 0 := by
  classical
  have checked (j : Fin D.measured.terminal.count) (w : Fin (D.measured.terminal.branch j).witnesses)
      (h : 0 < (D.measured.terminal.branch j).weight * returned (D.measured.terminal.branch j) w) :
      let b := D.measured.terminal.branch j
      (b.experiment.good b.target (b.experiment.observation w) ∧ ¬ b.heavy w) ↔
      F.positive heavy tagOk (f (D.measured.decode j w).1) (D.measured.decode j w).2 ∧
        ¬ heavy (f (D.measured.decode j w).1) :=
    and_congr (D.good j w h) (not_congr (D.heavyClass j w h))
  change (∑ j, (D.measured.terminal.branch j).weight *
    (D.measured.terminal.branch j).restricted (fun w => ¬(D.measured.terminal.branch j).heavy w)) = _
  rw [D.measured.restricted_eq_score (fun j w => ¬(D.measured.terminal.branch j).heavy w)
    (fun v => F.positive heavy tagOk (f v.1) v.2 ∧ ¬heavy (f v.1)) checked, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : heavy (f x)
  · simp [hx]
  · have push (g : Fin F.experiment.seeds) :
        (if F.positive heavy tagOk (f x) g then D.measured.mass (x,g) else 0) =
          D.preimageMass x * (if F.positive heavy tagOk (f x) g then F.experiment.seedMass g else 0) := by
      by_cases hg : F.positive heavy tagOk (f x) g
      · simp only [hg, ite_true]
        exact (D.fresh x g).trans (mul_comm _ _)
      · simp [hg]
    simp only [hx, not_false_eq_true, and_true, ite_true]
    rw [FingerprintExperiment.positive, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : F.positive heavy tagOk (f x) g <;>
      simpa [Fingerprints.positive] using push g

theorem heavy_le : D.measured.terminal.heavyMass ≤ ∑ x,
    if heavy (f x) ∧ tagOk (f x) then D.preimageMass x else 0 := by
  classical
  have checked (j : Fin D.measured.terminal.count) (w : Fin (D.measured.terminal.branch j).witnesses)
      (h : 0 < (D.measured.terminal.branch j).weight * returned (D.measured.terminal.branch j) w) :
      let b := D.measured.terminal.branch j
      (b.experiment.good b.target (b.experiment.observation w) ∧ b.heavy w) ↔
      F.positive heavy tagOk (f (D.measured.decode j w).1) (D.measured.decode j w).2 ∧
        (heavy (f (D.measured.decode j w).1) ∧ tagOk (f (D.measured.decode j w).1)) := by
    simp only [D.good j w h, D.heavyClass j w h, D.verified j w h, and_true]
  change (∑ j, (D.measured.terminal.branch j).weight *
    (D.measured.terminal.branch j).restricted (D.measured.terminal.branch j).heavy) ≤ _
  rw [D.measured.restricted_eq_score (fun j => (D.measured.terminal.branch j).heavy)
    (fun v => F.positive heavy tagOk (f v.1) v.2 ∧ (heavy (f v.1) ∧ tagOk (f v.1))) checked,
    Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : heavy (f x) ∧ tagOk (f x)
  · simp only [hx, and_true, ite_true, preimageMass]
    exact Finset.sum_le_sum fun g _ => by
      split
      · exact le_rfl
      · exact D.measured.mass_nonneg (x,g)
  · simp [hx]

end TargetReadout

private theorem sum_probability {A : Type} [Fintype A] (μ : PMF A) : (∑ a, (μ a).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a),
    ← tsum_fintype (L := SummationFilter.unconditional A), μ.tsum_coe, ENNReal.toReal_one]

section PreparedRows

open SourceStopExecution.Quantum NativeSourcePair

variable {X H : Type} [Fintype H] {d estimates seeds : ℕ} [Nonempty (Fin seeds)]

/-- A returned row may depend on every earlier coin and measured record. At
    the chosen endpoint the current seed is drawn by `witnessRead`, after the
    prepared state and the public return decision are fixed. -/
theorem prepared_seed_factor (weight : H → ℝ) (estimate : H → Fin estimates)
    (prepared : H → ProverInstruments.State d) (accept : H → Fin d → Prop)
    (decode : H → Fin d → X) (x : X) (g : Fin seeds) :
    (∑ h, weight h * ∑ j, if accept h j ∧ decode h j = x then
      ((witnessRead (estimate h) (prepared h)) (some (estimate h,g,j))).toReal else 0) =
      ((PMF.uniformOfFintype (Fin seeds)) g).toReal * ∑ h, weight h *
        ∑ j, if accept h j ∧ decode h j = x then (basis (prepared h) j).toReal else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  let p := ((PMF.uniformOfFintype (Fin seeds)) g).toReal
  have row (j : Fin d) :
      (if accept h j ∧ decode h j = x then
        ((witnessRead (estimate h) (prepared h)) (some (estimate h,g,j))).toReal else 0) =
      p * (if accept h j ∧ decode h j = x then (basis (prepared h) j).toReal else 0) := by
    by_cases hj : accept h j ∧ decode h j = x
    · simp only [hj, true_and, ite_true, witnessRead_apply, ENNReal.toReal_mul, p]
    · simp [hj]
  rw [show (∑ j : Fin d, _) = _ from Finset.sum_congr rfl (fun j _ => row j), ← Finset.mul_sum]
  ring

/-- A local replay of the verified return rows through the actual prepared
    witness read gives the fresh-fingerprint field of `TargetReadout`. -/
theorem fresh_from_prepared_rows (D : DecodedFamily (X × Fin seeds))
    (weight : H → ℝ) (estimate : H → Fin estimates)
    (prepared : H → ProverInstruments.State d) (accept : H → Fin d → Prop)
    (decode : H → Fin d → X)
    (rows : ∀ x g, D.mass (x,g) = ∑ h, weight h * ∑ j, if accept h j ∧ decode h j = x then
      ((witnessRead (estimate h) (prepared h)) (some (estimate h,g,j))).toReal else 0) :
    ∀ x g, D.mass (x,g) = ((PMF.uniformOfFintype (Fin seeds)) g).toReal * ∑ g', D.mass (x,g') := by
  intro x g
  let m := ∑ h, weight h * ∑ j, if accept h j ∧ decode h j = x then (basis (prepared h) j).toReal else 0
  have factor (seed : Fin seeds) : D.mass (x,seed) = ((PMF.uniformOfFintype (Fin seeds)) seed).toReal * m :=
    (rows x seed).trans (prepared_seed_factor weight estimate prepared accept decode x seed)
  rw [factor g]
  apply congrArg (((PMF.uniformOfFintype (Fin seeds)) g).toReal * ·)
  simp_rw [factor]
  rw [← Finset.sum_mul, sum_probability, one_mul]

end PreparedRows

/-- Complete a subnormalized measured return law by sending the remaining
    mass to `none`. The physical inverter uses only this verified readout. -/
def finishLaw {Y : Type} [Fintype Y] (mass : Y → ℝ) (hp : ∀ y, 0 ≤ mass y)
    (ht : ∑ y, mass y ≤ 1) : PMF (Option Y) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (o.elim (1 - ∑ y, mass y) mass)) (by
    rw [Fintype.sum_option]
    change ENNReal.ofReal (1 - ∑ y, mass y) + (∑ y, ENNReal.ofReal (mass y)) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp y),
      ← ENNReal.ofReal_add (sub_nonneg.mpr ht) (Finset.sum_nonneg fun y _ => hp y)]
    simp)

@[simp] theorem finishLaw_some {Y : Type} [Fintype Y] (mass : Y → ℝ) (hp : ∀ y, 0 ≤ mass y)
    (ht : ∑ y, mass y ≤ 1) (y : Y) : ((finishLaw mass hp ht) (some y)).toReal = mass y := by
  simp [finishLaw, hp]

/-- The native verifier generates these public choices before seeing the
    challenged image. The target seed and tag are independent in the uniform game. -/
structure TargetSchedule (d : ℕ) (Λ : ℝ) where
  contexts : ℕ
  contextLaw : PMF (Fin contexts)
  seedWidth : Fin contexts → ℕ
  t : Fin contexts → ℕ
  delta₁ : Fin contexts → ℕ
  delta₃ : Fin contexts → ℕ
  budget : ∀ i, (2 : ℝ)^(delta₁ i + delta₃ i) ≤ Λ
  label : (i : Fin contexts) → Bits (seedWidth i) → Bits d → Bits (t i - delta₁ i)

namespace TargetSchedule
variable {n d : ℕ} {Λ : ℝ} (P : TargetSchedule d Λ)

abbrev Seed (i : Fin P.contexts) := Bits (P.seedWidth i)
abbrev Tag (i : Fin P.contexts) := Bits (P.t i - P.delta₁ i)
abbrev Context := Σ i : Fin P.contexts, P.Seed i × P.Tag i

def heavy (f : Bits n → Bits d) (i : Fin P.contexts) (y : Bits d) : Prop :=
  1 / (2 : ℝ)^(P.t i + P.delta₃ i) ≤ HeavyTransfer.imageMass f y

def weight (v : P.Context) : ℝ :=
  (P.contextLaw v.1).toReal * ((PMF.uniformOfFintype (P.Seed v.1)) v.2.1).toReal *
    ((PMF.uniformOfFintype (P.Tag v.1)) v.2.2).toReal

theorem weight_nonneg (v : P.Context) : 0 ≤ P.weight v := by
  unfold weight
  positivity

theorem weight_total : (∑ v, P.weight v) = 1 := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, weight]
  calc
    _ = ∑ i, ∑ s : P.Seed i, (P.contextLaw i).toReal * ((PMF.uniformOfFintype (P.Seed i)) s).toReal := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro s _
      let p := (P.contextLaw i).toReal * ((PMF.uniformOfFintype (P.Seed i)) s).toReal
      change (∑ a : P.Tag i, p * ((PMF.uniformOfFintype (P.Tag i)) a).toReal) = p
      calc
        _ = p * ∑ a : P.Tag i, ((PMF.uniformOfFintype (P.Tag i)) a).toReal := (Finset.mul_sum ..).symm
        _ = _ := by rw [sum_probability, mul_one]
    _ = ∑ i, (P.contextLaw i).toReal := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = (P.contextLaw i).toReal * ∑ s : P.Seed i,
            ((PMF.uniformOfFintype (P.Seed i)) s).toReal := (Finset.mul_sum ..).symm
        _ = _ := by rw [sum_probability, mul_one]
    _ = 1 := sum_probability _

theorem heavy_count (f : Bits n → Bits d) (i : Fin P.contexts) :
    ((Finset.univ.filter (P.heavy f i)).card : ℝ) ≤ (2 : ℝ)^(P.t i + P.delta₃ i) := by
  have h : (∑ y : Bits d, HeavyTransfer.imageMass f y) = 1 := sum_probability _
  let H := Finset.univ.filter (P.heavy f i)
  have bound : (∑ y ∈ H, 1 / (2 : ℝ)^(P.t i + P.delta₃ i)) ≤ 1 := by
    have localBound (y : Bits d) (hy : y ∈ H) :
        1 / (2 : ℝ)^(P.t i + P.delta₃ i) ≤ HeavyTransfer.imageMass f y :=
      (Finset.mem_filter.mp hy).2
    refine (Finset.sum_le_sum (s := H) localBound).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => ENNReal.toReal_nonneg)).trans_eq h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div] at bound
  simpa only [one_mul] using (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^(P.t i + P.delta₃ i))).mp bound

end TargetSchedule

structure Family {n d : ℕ} (f : Bits n → Bits d) (Λ : ℝ) (range : ℕ) where
  schedule : TargetSchedule d Λ
  fingerprints : Fingerprints d range
  readout : ∀ v : schedule.Context,
    TargetReadout f fingerprints (schedule.heavy f v.1) (fun y => schedule.label v.1 v.2.1 y = v.2.2)

namespace Family
variable {n d range : ℕ} {Λ : ℝ} {f : Bits n → Bits d} (S : Family f Λ range)

abbrev Context := S.schedule.Context

def extract (v : S.Context) : PMF (Option (Bits n)) :=
  finishLaw (S.readout v).preimageMass (S.readout v).preimageMass_nonneg (S.readout v).preimageMass_total

def transfer : HeavyTransfer f Λ where
  contexts := S.schedule.contexts
  contextLaw := S.schedule.contextLaw
  seedWidth := S.schedule.seedWidth
  t := S.schedule.t
  delta₁ := S.schedule.delta₁
  delta₃ := S.schedule.delta₃
  budget := S.schedule.budget
  label := S.schedule.label
  extract i s a := S.extract ⟨i,s,a⟩

abbrev History := Σ v : S.Context, Fin (S.readout v).measured.terminal.count

private def histories : S.History ≃ Fin (Fintype.card S.History) := Fintype.equivFin _

private def branch (v : S.History) : SourceTerminalBranch :=
  let b := (S.readout v.1).measured.terminal.branch v.2
  { b with
    weight := S.schedule.weight v.1 * b.weight
    weight_nonneg := mul_nonneg (S.schedule.weight_nonneg _) b.weight_nonneg }

/-- All terminal rows use the same context, seed and tag coins as the
    extractor. This reindexing does not renormalize aborted branches. -/
def terminal : SourceTerminalFamily where
  count := Fintype.card S.History
  branch j := S.branch (S.histories.symm j)
  subnormalized := by
    let charged (v : S.History) := (S.branch v).weight * ‖(S.branch v).state‖ ^ 2
    change (∑ j : Fin (Fintype.card S.History), charged (S.histories.symm j)) ≤ 1
    have reindex : (∑ j : Fin (Fintype.card S.History), charged (S.histories.symm j)) = ∑ v, charged v := by
      simpa only [Equiv.symm_apply_apply] using
        (S.histories.sum_comp (fun j => charged (S.histories.symm j))).symm
    rw [reindex, Fintype.sum_sigma]
    calc
      _ = ∑ v : S.Context, S.schedule.weight v *
          ∑ j, ((S.readout v).measured.terminal.branch j).weight *
            ‖((S.readout v).measured.terminal.branch j).state‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ ≤ ∑ v : S.Context, S.schedule.weight v * 1 := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (S.readout v).measured.terminal.subnormalized (S.schedule.weight_nonneg v)
      _ = 1 := by simp only [mul_one, S.schedule.weight_total]

private theorem terminal_score (score : SourceTerminalBranch → ℝ)
    (agree : ∀ v : S.History, score (S.branch v) = score ((S.readout v.1).measured.terminal.branch v.2)) :
    (∑ j, (S.terminal.branch j).weight * score (S.terminal.branch j)) =
      ∑ v : S.Context, S.schedule.weight v *
        ∑ j, ((S.readout v).measured.terminal.branch j).weight * score ((S.readout v).measured.terminal.branch j) := by
  change (∑ j : Fin (Fintype.card S.History), (S.branch (S.histories.symm j)).weight *
    score (S.branch (S.histories.symm j))) = _
  have reindex := (S.histories.sum_comp (fun j : Fin (Fintype.card S.History) =>
    (S.branch (S.histories.symm j)).weight * score (S.branch (S.histories.symm j)))).symm
  simp only [Equiv.symm_apply_apply] at reindex
  rw [reindex, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [agree ⟨v,j⟩]
  exact mul_assoc _ _ _

theorem terminal_original : S.terminal.originalMass =
    ∑ v : S.Context, S.schedule.weight v * (S.readout v).measured.terminal.originalMass :=
  S.terminal_score (·.observed) (fun _ => rfl)

theorem terminal_heavy : S.terminal.heavyMass =
    ∑ v : S.Context, S.schedule.weight v * (S.readout v).measured.terminal.heavyMass :=
  S.terminal_score (fun b => b.restricted b.heavy) (fun _ => rfl)

theorem terminal_light : S.terminal.lightMass =
    ∑ v : S.Context, S.schedule.weight v * (S.readout v).measured.terminal.lightMass :=
  S.terminal_score (fun b => b.restricted (fun w => ¬b.heavy w)) (fun _ => rfl)

def bucket (v : S.Context) : Finset (Fin S.fingerprints.experiment.values) :=
  S.fingerprints.bucket (S.schedule.heavy f v.1) (fun y => S.schedule.label v.1 v.2.1 y = v.2.2)

private def opening (v : S.Context) (y : Fin S.fingerprints.experiment.values) : ℝ :=
  if S.schedule.heavy f v.1 (S.fingerprints.value.symm y) then 0 else
    ∑ x, if S.fingerprints.value (f x) = y then (S.readout v).preimageMass x else 0

private theorem opening_nonneg (v : S.Context) (y : Fin S.fingerprints.experiment.values) :
    0 ≤ S.opening v y := by
  unfold opening
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun x _ => by
      split
      · exact (S.readout v).preimageMass_nonneg x
      · exact le_rfl

private theorem opening_score (v : S.Context) (g : Fin S.fingerprints.experiment.values → ℝ) :
    (∑ y, S.opening v y * g y) = ∑ x, if ¬S.schedule.heavy f v.1 (f x) then
      (S.readout v).preimageMass x * g (S.fingerprints.value (f x)) else 0 := by
  calc
    _ = ∑ y, ∑ x, if S.fingerprints.value (f x) = y ∧
        ¬S.schedule.heavy f v.1 (S.fingerprints.value.symm y) then
        (S.readout v).preimageMass x * g y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : S.schedule.heavy f v.1 (S.fingerprints.value.symm y) <;>
        simp [opening, hy, Finset.sum_mul, ite_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (S.fingerprints.value (f x))]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp

private theorem opening_total (v : S.Context) : (∑ y, S.opening v y) ≤ 1 := by
  have h := S.opening_score v (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  exact (Finset.sum_le_sum fun x _ => by
    split
    · exact le_rfl
    · exact (S.readout v).preimageMass_nonneg x).trans (S.readout v).preimageMass_total

private theorem tag_bucket_bound (i : Fin S.schedule.contexts) (s : S.schedule.Seed i) :
    (∑ a : S.schedule.Tag i, ((PMF.uniformOfFintype (S.schedule.Tag i)) a).toReal *
      (S.bucket ⟨i,s,a⟩).card) ≤ Λ := by
  let H := Finset.univ.filter fun y : Fin S.fingerprints.experiment.values =>
    S.schedule.heavy f i (S.fingerprints.value.symm y)
  let label (y : Fin S.fingerprints.experiment.values) := S.schedule.label i s (S.fingerprints.value.symm y)
  have p : H.card = ∑ a : S.schedule.Tag i, (S.bucket ⟨i,s,a⟩).card := by
    simpa [H, label, bucket, Fingerprints.bucket, Finset.filter_filter] using
      (Finset.card_eq_sum_card_fiberwise (s := H) (t := Finset.univ) (f := label)
        (fun _ _ => Finset.mem_univ _))
  have mapH : (Finset.univ.filter (S.schedule.heavy f i)).map S.fingerprints.value.toEmbedding = H := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, H, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x,hx,e⟩
      rwa [← e, Equiv.symm_apply_apply]
    · intro hy
      exact ⟨S.fingerprints.value.symm y,hy,S.fingerprints.value.apply_symm_apply y⟩
  have hH : (H.card : ℝ) ≤ (2 : ℝ)^(S.schedule.t i + S.schedule.delta₃ i) := by
    rw [← mapH, Finset.card_map]
    exact S.schedule.heavy_count f i
  have width : S.schedule.t i + S.schedule.delta₃ i ≤
      S.schedule.t i - S.schedule.delta₁ i + (S.schedule.delta₁ i + S.schedule.delta₃ i) := by omega
  simp only [HeavyTransfer.uniform_bit_mass, one_div_mul_eq_div]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← p]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^(S.schedule.t i - S.schedule.delta₁ i))).mpr
  calc
    _ ≤ _ := hH
    _ ≤ (2 : ℝ)^((S.schedule.t i - S.schedule.delta₁ i) +
        (S.schedule.delta₁ i + S.schedule.delta₃ i)) := pow_le_pow_right₀ (by norm_num) width
    _ ≤ _ := by
      rw [pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (S.schedule.budget i) (by positivity)

theorem mean_bucket : (∑ v : S.Context, S.schedule.weight v * (S.bucket v).card) ≤ Λ := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ s : S.schedule.Seed i, (S.schedule.contextLaw i).toReal *
        (((PMF.uniformOfFintype (S.schedule.Seed i)) s).toReal * Λ) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => ?_
      simp only [TargetSchedule.weight, mul_assoc]
      let p := (S.schedule.contextLaw i).toReal
      let q := ((PMF.uniformOfFintype (S.schedule.Seed i)) s).toReal
      let f (a : S.schedule.Tag i) := ((PMF.uniformOfFintype (S.schedule.Tag i)) a).toReal * (S.bucket ⟨i,s,a⟩).card
      change (∑ a, p * (q * f a)) ≤ p * (q * Λ)
      calc
        _ = p * ∑ a, q * f a := (Finset.mul_sum ..).symm
        _ = p * (q * ∑ a, f a) := congrArg (p * ·) (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (S.tag_bucket_bound i s) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = ∑ i, (S.schedule.contextLaw i).toReal * Λ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, ← Finset.sum_mul, sum_probability, one_mul]
    _ = _ := by rw [← Finset.sum_mul, sum_probability, one_mul]

private def contextIndex : S.Context ≃ Fin (Fintype.card S.Context) := Fintype.equivFin _

def fingerprintBudget : FingerprintBudget range Λ where
  test := S.fingerprints.experiment
  contexts := Fintype.card S.Context
  weight i := S.schedule.weight (S.contextIndex.symm i)
  weight_nonneg i := S.schedule.weight_nonneg _
  bucket i := S.bucket (S.contextIndex.symm i)
  meanBucket := by
    rw [← S.contextIndex.sum_comp]
    simpa only [Equiv.symm_apply_apply] using S.mean_bucket
  opening i := S.opening (S.contextIndex.symm i)
  opening_nonneg i y := S.opening_nonneg _ y
  light i y hy := by
    unfold opening
    apply ite_eq_left
    exact ((S.fingerprints.mem_bucket _ _ y).mp hy).1
  mass_le_one i := S.opening_total _

theorem light_eq_fingerprint : S.terminal.lightMass = S.fingerprintBudget.falsePositive := by
  rw [S.terminal_light]
  unfold FingerprintBudget.falsePositive
  change _ = ∑ i : Fin (Fintype.card S.Context), S.schedule.weight (S.contextIndex.symm i) *
    ∑ y, S.opening (S.contextIndex.symm i) y *
      S.fingerprints.experiment.positive (S.bucket (S.contextIndex.symm i)) y
  conv_rhs => rw [← S.contextIndex.sum_comp]
  simp only [Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg (fun x : ℝ => S.schedule.weight v * x)
  rw [S.opening_score, (S.readout v).light_eq]
  rfl

private theorem heavy_at (v : S.Context) : (S.readout v).measured.terminal.heavyMass ≤
    ∑ y, if S.transfer.Heavy v.1 y ∧ S.transfer.label v.1 v.2.1 y = v.2.2 then
      S.transfer.returnedFiber v.1 v.2.1 v.2.2 y else 0 := by
  refine (S.readout v).heavy_le.trans_eq ?_
  let H (y : Bits d) := S.schedule.heavy f v.1 y ∧ S.schedule.label v.1 v.2.1 y = v.2.2
  calc
    _ = ∑ x, ∑ y, if H y ∧ f x = y then (S.readout v).preimageMass x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (f x)]
      · simp [H]
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : H y
      · have ht : S.transfer.Heavy v.1 y ∧ S.transfer.label v.1 v.2.1 y = v.2.2 := hy
        rw [ite_eq_left ht]
        unfold HeavyTransfer.returnedFiber
        simp only [hy, true_and]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : f x = y <;> simp [hx, transfer, extract]
      · have ht : ¬(S.transfer.Heavy v.1 y ∧ S.transfer.label v.1 v.2.1 y = v.2.2) := hy
        simp [hy, ht]

theorem heavy_le_transfer : S.terminal.heavyMass ≤ S.transfer.uniformHeavyMass := by
  calc
    _ = ∑ v : S.Context, S.schedule.weight v * (S.readout v).measured.terminal.heavyMass := S.terminal_heavy
    _ ≤ ∑ v : S.Context, S.schedule.weight v * ∑ y,
        if S.transfer.Heavy v.1 y ∧ S.transfer.label v.1 v.2.1 y = v.2.2 then
          S.transfer.returnedFiber v.1 v.2.1 v.2.2 y else 0 :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (S.heavy_at v) (S.schedule.weight_nonneg v)
    _ = _ := by
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, TargetSchedule.weight, HeavyTransfer.uniformHeavyMass,
        HeavyTransfer.publicAverage, HeavyTransfer.uniformGiven, Finset.mul_sum, mul_assoc]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : S.transfer.Heavy i y ∧ S.transfer.label i s y = a
      · simp only [h]
        rfl
      · simp only [h, ite_false]
        rfl

/-- Combine the CHV lower bound on the coarse terminal mass with the range and probability
bounds. The measured rows determine the finer witnesses and the change of challenge
distribution. -/
def certificate {n d : ℕ} {f : Bits n → Bits d} {Λ : ℝ} (range C M q : ℕ+)
    (S : Family f Λ range) {pair tau floor : ℝ} (hΛ : 0 < Λ) (htau : 0 < tau)
    (chv : tau ≤ pair → tau ^ 2 / ((C : ℝ) * M * q ^ 2) ≤ S.terminal.originalMass)
    (rangeBound : (1 : ℝ) / range ≤ (tau ^ 2 / ((C : ℝ) * M * q ^ 2) / Λ) / 2)
    (floorBound : floor ≤ (tau ^ 2 / ((C : ℝ) * M * q ^ 2) / Λ) / 2) :
    SourceExtractionAt f S.transfer.inverterLaw pair tau floor where
  terminal := S.terminal
  C := C
  M := M
  q := q
  R := range
  bucketBound := Λ
  bucketBound_pos := hΛ
  threshold_pos := htau
  chv := chv
  fingerprint := S.fingerprintBudget
  measuredLight := S.light_eq_fingerprint.le
  transfer := S.transfer
  heavyOutputs := S.heavy_le_transfer
  implementsInverter _ := rfl
  rangeBudget := rangeBound
  floorBudget := floorBound

end Family

/-- The same public label length and private-output width are used in every
    extractor context, as required by the CHV theorem. -/
structure CommonLengths {n d range : ℕ} {f : Bits n → Bits d} {Λ : ℝ} (S : Family f Λ range) where
  k : ℕ+
  q : ℕ+
  width_le : k ≤ q
  targetWidth : ∀ i, S.schedule.seedWidth i + (S.schedule.t i - S.schedule.delta₁ i) = (q : ℕ)
  indexCount : ∀ v j, ((S.readout v).measured.terminal.branch j).indices = 2^(k : ℕ)
  labelCount : ∀ v j, ((S.readout v).measured.terminal.branch j).labels = 2^(q : ℕ)

def CommonLengths.M {n d range : ℕ} {f : Bits n → Bits d} {Λ : ℝ} {S : Family f Λ range}
    (L : CommonLengths S) : ℕ+ := ⟨2^(L.k : ℕ), by positivity⟩

section Recorder
open SourceStopExecution.Recorder
open NativeSourcePair

/-- Instantiate the external CHV guarantee at the exact measured pair
    sampler. The counting reduction's `pairProbability` is obtained by the
    operational pair replay equality and is not a separate input statistic. -/
def ofRecorded {n d sites padded sdim estimates seeds indices : ℕ} {Image : Type} {f : Bits n → Bits d}
    {Λ tau floor : ℝ} (range : ℕ+) (R : Operations sites padded sdim estimates seeds indices range Image)
    [Nonempty (Fin seeds)] (start : Memory sdim) (T : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (S : Family f Λ range) (L : CommonLengths S) (C : ℕ+) (hΛ : 0 < Λ) (htau : 0 < tau)
    (chv : tau ≤ (((sampledFull R start T).map (score R)) true).toReal →
      tau ^ 2 / ((C : ℝ) * L.M * L.q ^ 2) ≤ S.terminal.originalMass)
    (rangeBound : (1 : ℝ) / range ≤ (tau ^ 2 / ((C : ℝ) * L.M * L.q ^ 2) / Λ) / 2)
    (floorBound : floor ≤ (tau ^ 2 / ((C : ℝ) * L.M * L.q ^ 2) / Λ) / 2) :
    SourceExtractionAt f S.transfer.inverterLaw (R.pairProbability start T) tau floor := by
  apply Family.certificate range C L.M L.q S hΛ htau _ rangeBound floorBound
  simpa only [sampledPair_eq_actual, R.pairProbability_eq_sampled] using chv

end Recorder

/-- A polynomial upper bound on the loss denominator gives a fixed inverse
    power floor. One additional power pays for the factor of two. -/
theorem floorBudget_of_polynomial {n k l : ℕ} (hn : 1 ≤ n) {loss tau : ℝ}
    (hloss : 0 < loss) (hpoly : loss ≤ (↑(n+1) : ℝ)^l) (htau : inversePower n k ≤ tau) :
    inversePower n (2*k+l+1) ≤ (tau^2 / loss) / 2 := by
  let x : ℝ := ↑(n+1)
  have hx : 0 < x := by positivity
  have htwo : 2 ≤ x := by
    change (2 : ℝ) ≤ (↑(n+1) : ℝ)
    exact_mod_cast (show 2 ≤ n+1 by omega)
  have invhalf : x⁻¹ ≤ (2 : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) htwo
  have nonneg : 0 ≤ inversePower n k := by unfold inversePower; positivity
  calc
    _ = (inversePower n k)^2 / x^l * x⁻¹ := by
      change (x⁻¹)^(2*k+l+1) = ((x⁻¹)^k)^2 / x^l * x⁻¹
      rw [show 2*k+l+1 = k*2+l+1 by omega, pow_add _ (k*2+l) 1, pow_add _ (k*2) l, pow_mul]
      simp [div_eq_mul_inv, inv_pow]
    _ ≤ ((inversePower n k)^2 / x^l) / 2 := by
      rw [div_eq_mul_inv ((inversePower n k)^2 / x^l)]
      exact mul_le_mul_of_nonneg_left invhalf (by positivity)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (div_le_div_of_nonneg_left (by positivity) hloss hpoly).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ nonneg htau 2) hloss.le)

def fingerprintRange (target : ℕ) : ℕ+ := ⟨2^(Nat.clog 2 target), by positivity⟩

theorem le_fingerprintRange (target : ℕ) : target ≤ (fingerprintRange target : ℕ) :=
  Nat.le_pow_clog (by decide) target

theorem fingerprintRange_le {target : ℕ} (htarget : 0 < target) :
    (fingerprintRange target : ℕ) ≤ 2*target := by
  change 2^(Nat.clog 2 target) ≤ 2*target
  by_cases h : 1 < target
  · have hclog := Nat.clog_pos (by decide : 1 < (2 : ℕ)) h
    have hj := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) h
    rw [show Nat.clog 2 target = (Nat.clog 2 target - 1)+1 by omega, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 hj.le
  · have hone : target = 1 := by omega
    subst target
    simp

/-- The explicit power-of-two range needed at an inverse-power stopping threshold. -/
def recordingRange (n k denominator : ℕ) : ℕ+ := fingerprintRange (2 * denominator * (n+1)^(2*k))

theorem recordingRange_bound {n k denominator l : ℕ} (hn : 1 ≤ n)
    (hden : 0 < denominator) (hpoly : denominator ≤ (n+1)^l) :
    (recordingRange n k denominator : ℕ) ≤ (n+1)^(l+2*k+2) := by
  have h2 : 4 ≤ (n+1)^2 := by nlinarith
  calc
    _ ≤ 2 * (2 * denominator * (n+1)^(2*k)) := fingerprintRange_le (by positivity)
    _ = 4 * (denominator * (n+1)^(2*k)) := by ring
    _ ≤ 4 * ((n+1)^l * (n+1)^(2*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpoly)
    _ ≤ _ := by
      rw [pow_add, pow_add, mul_comm (4 : ℕ)]
      exact Nat.mul_le_mul_left _ h2

theorem recordingRange_budget {n k denominator : ℕ} {loss tau : ℝ} (hloss : 0 < loss)
    (hden : loss ≤ (denominator : ℝ)) (htau : inversePower n k ≤ tau) :
    1 / (recordingRange n k denominator : ℝ) ≤ (tau^2 / loss) / 2 := by
  let x : ℝ := ↑(n+1)
  have hx : 0 < x := by positivity
  have nonneg : 0 ≤ inversePower n k := by unfold inversePower; positivity
  have scaled : 2*loss*x^(2*k) ≤ (recordingRange n k denominator : ℝ) := by
    calc
      _ ≤ 2 * (denominator : ℝ) * x^(2*k) := by gcongr
      _ ≤ _ := by
        have h := le_fingerprintRange (2 * denominator * (n+1)^(2*k))
        change (2 : ℝ) * denominator * (↑(n+1) : ℝ)^(2*k) ≤
          ((recordingRange n k denominator : ℕ) : ℝ)
        exact_mod_cast h
  have cancel : (inversePower n k)^2 * x^(2*k) = 1 := by
    change (((x⁻¹)^k)^2) * x^(2*k) = 1
    rw [← pow_mul, mul_comm k 2, inv_pow, inv_mul_cancel₀ (by positivity)]
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (inversePower n k)^2 * (2*loss*x^(2*k)) := by calc
      _ = 2*loss * ((inversePower n k)^2 * x^(2*k)) := by rw [cancel]; ring
      _ = _ := by ring
    _ ≤ (inversePower n k)^2 * (recordingRange n k denominator : ℝ) :=
      mul_le_mul_of_nonneg_left scaled (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonneg htau 2) (by positivity)

section ScheduledRecorder
open SourceStopExecution.Recorder NativeSourcePair

/-- Use the explicit fingerprint range and a fixed inverse-power output floor.
    Only a polynomial bound on the actual loss denominator is required. -/
def ofRecordedScheduled {n d sites padded sdim estimates seeds indices : ℕ} {Image : Type}
    {f : Bits n → Bits d} {Λ tau : ℝ} {k l denominator : ℕ} (hn : 1 ≤ n)
    (R : Operations sites padded sdim estimates seeds indices (recordingRange n k denominator : ℕ) Image)
    [Nonempty (Fin seeds)] (start : Memory sdim) (T : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (S : Family f Λ (recordingRange n k denominator)) (L : CommonLengths S) (C : ℕ+)
    (hΛ : 0 < Λ) (htau : inversePower n k ≤ tau)
    (hden : ((C : ℝ) * L.M * L.q^2) * Λ ≤ (denominator : ℝ))
    (hpoly : ((C : ℝ) * L.M * L.q^2) * Λ ≤ (↑(n+1) : ℝ)^l)
    (chv : tau ≤ (((sampledFull R start T).map (score R)) true).toReal →
      tau ^ 2 / ((C : ℝ) * L.M * L.q ^ 2) ≤ S.terminal.originalMass) :
    SourceExtractionAt f S.transfer.inverterLaw (R.pairProbability start T) tau (inversePower n (2*k+l+1)) := by
  have ht : 0 < tau := lt_of_lt_of_le (by unfold inversePower; positivity) htau
  have hloss : 0 < ((C : ℝ) * L.M * L.q^2) * Λ := by positivity
  apply ofRecorded (recordingRange n k denominator) R start T S L C hΛ ht chv
  · simpa only [div_div] using recordingRange_budget (denominator := denominator) hloss hden htau
  · simpa only [div_div] using floorBudget_of_polynomial hn hloss hpoly htau

end ScheduledRecorder

end
end OwfCommit.NativeSourceInversion
