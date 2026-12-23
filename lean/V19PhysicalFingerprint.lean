import V19LoggedFingerprint
import V19MaskCandidates

/-! A single physical source draw, with the repair outcome summed out.
The fresh basis coordinate refines the logged marginal for the analysis. -/
namespace OwfCommit.V19PhysicalFingerprint

open NativeSenderOpening SourceStopExecution.Recorder V19SourceExtraction V19LoggedFingerprint
open scoped Classical ENNReal
noncomputable section

variable {d b dim sites padded estimates indices : ℕ}

private abbrev Seeds (d b : ℕ) := Fin (2^fingerprintBits d b)
private abbrev ProtectedTable (d sites indices : ℕ) := Fin sites → Fin indices → Finset (Bits d)
private abbrev Payload (d b indices : ℕ) := Seeds d b × Record indices (2^b)
private abbrev Marked (d b dim indices : ℕ) := Option (Fin dim × Payload d b indices)
private abbrev Ops (d b dim sites padded estimates indices : ℕ) :=
  Operations sites padded dim estimates (2^fingerprintBits d b) indices (2^b) (Bits d)

private instance seedNonempty (d b : ℕ) : Nonempty (Seeds d b) :=
  ⟨⟨0,by positivity⟩⟩

variable (R : Ops d b dim sites padded estimates indices)
  (s : Memory dim) (slot : Fin padded)

/-- A refinement with the same logged law as the physical draw. The
coordinate used to classify the image is kept only in the analysis. -/
def markedDraw : PMF (Marked d b dim indices) :=
  (R.fresh s).bind fun
    | none => PMF.pure none
    | some j => (PMF.uniformOfFintype (Seeds d b)).map fun g => some (j,g,R.read slot g j)

theorem marked_observed : (markedDraw R s slot).map (Option.map Prod.snd) =
    (R.draw s slot).map Operations.observed := by
  rw [markedDraw,Operations.observed_law,PMF.map_bind]
  apply congrArg (PMF.bind (R.fresh s))
  funext o
  cases o <;> simp [PMF.map_comp,Function.comp_def,PMF.pure_map]

variable (table : ProtectedTable d sites indices)

private def positive (o : Option (Payload d b indices)) : Option ℕ :=
  ({R with heavy := table}).positiveObserved slot o

private theorem positive_log (matched : R.fingerprint = fingerprint d b)
    (o : Outcome estimates (2^fingerprintBits d b) indices (2^b)) :
    positive R slot table (Operations.observed o) =
      V19LoggedCandidates.readPositive table (fingerprint d b) slot o := by
  rcases o with _ | ⟨e,g,r,ok⟩
  · rfl
  rcases r with _ | ⟨z,fp⟩
  · rfl
  simp [positive,Operations.positiveObserved,Operations.observed,V19LoggedCandidates.readPositive,matched]

/-- Erasing the analytical basis coordinate preserves exactly the
positivity indicator computed from the physical log. -/
theorem marked_positive (matched : R.fingerprint = fingerprint d b) :
    (markedDraw R s slot).map (fun o => positive R slot table (o.map Prod.snd)) =
      (R.draw s slot).map (V19LoggedCandidates.readPositive table (fingerprint d b) slot) := by
  rw [show (fun o => positive R slot table (o.map Prod.snd)) =
    positive R slot table ∘ Option.map Prod.snd from rfl,← PMF.map_comp,marked_observed,PMF.map_comp]
  exact congrArg (fun f => (R.draw s slot).map f) (funext (positive_log R slot table matched))

variable (site : Fin sites) (light : Bits d → Prop)

/-- The mass of a positive record whose fresh basis outcome represents a
light, accepted opening at this source. Both repair outcomes are included. -/
def lightPositive (o : Marked d b dim indices) : Prop :=
  match o with
  | none => False
  | some (j,p) => R.accepted j = true ∧ light (R.image site j) ∧
      positive R slot table (some p) = some (R.index site j).val

def lightMass : ℝ :=
  (((markedDraw R s slot).map fun o => decide (lightPositive R slot table site light o)) true).toReal

private def seedMass (j : Fin dim) : ℝ≥0∞ :=
  (((PMF.uniformOfFintype (Seeds d b)).map fun g =>
    decide (lightPositive R slot table site light (some (j,g,R.read slot g j)))) true)

private theorem lightMass_eq : lightMass R s slot table site light =
    ∑ j : Fin dim, ((R.fresh s) (some j)).toReal * (seedMass R slot table site light j).toReal := by
  unfold lightMass markedDraw
  rw [PMF.map_bind,PMF.bind_apply,tsum_fintype,Fintype.sum_option]
  have none : ((PMF.pure (α := Marked d b dim indices) none).map
      (fun o => decide (lightPositive R slot table site light o))) true = 0 := by
    have flag : decide (lightPositive R slot table site light none) = false := decide_eq_false (fun h => h)
    simp [PMF.pure_map,PMF.pure_apply,flag]
  simp only [none,mul_zero,zero_add,PMF.map_comp,Function.comp_def,seedMass]
  rw [ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · exact fun j _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- At a matching real source slot, condition only on the fresh basis
outcome. Its weight is the original weight before the fingerprint seed. -/
theorem light_le (matched : R.fingerprint = fingerprint d b) (same : slot.val = site.val)
    (outside : ∀ j, light (R.image site j) → R.image site j ∉ table site (R.index site j)) :
    lightMass R s slot table site light ≤
      ∑ j : Fin dim, ((R.fresh s) (some j)).toReal *
        (if R.accepted j = true ∧ light (R.image site j) then
          (table site (R.index site j)).card / (2 : ℝ)^b else 0) := by
  rw [lightMass_eq]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases relevant : R.accepted j = true ∧ light (R.image site j)
  · let z := R.index site j
    let y := R.image site j
    have inside : slot.val < sites := same.trans_lt site.isLt
    have index : (⟨slot.val,inside⟩ : Fin sites) = site := Fin.ext same
    have read (g : Seeds d b) : R.read slot g j = some (z,fingerprint d b g y) := by
      simp [Operations.read,inside,index,relevant.1,matched,z,y]
    have test (g : Seeds d b) :
        lightPositive R slot table site light (some (j,g,R.read slot g j)) ↔
          V19LoggedCandidates.readPositive table (fingerprint d b) slot
            (some ((0 : Fin 1),g,some (z,fingerprint d b g y),false)) = some z.val := by
      rw [read]
      simp only [lightPositive,relevant.1,relevant.2,true_and]
      simp [positive,Operations.positiveObserved,V19LoggedCandidates.readPositive,
        Operations.observed,matched,z]
    have seed : (seedMass R slot table site light j).toReal =
        (((PMF.uniformOfFintype (Seeds d b)).map (fun g => decide
          (V19LoggedCandidates.readPositive table (fingerprint d b) slot
            (some ((0 : Fin 1),g,some (z,fingerprint d b g y),false)) = some z.val))) true).toReal := by
      unfold seedMass
      congr 3
      funext g
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using test g)
    rw [seed,ite_eq_left relevant]
    exact V19LoggedFingerprint.false_positive table site slot same 0 z y (fun _ => false) (outside j relevant.2)
  · have flag (g : Seeds d b) :
        decide (lightPositive R slot table site light (some (j,g,R.read slot g j))) = false :=
      decide_eq_false (fun h => relevant ⟨h.1,h.2.1⟩)
    have constant : (fun g => decide (lightPositive R slot table site light (some (j,g,R.read slot g j)))) =
        Function.const (Seeds d b) false := funext flag
    rw [seedMass,constant,ite_eq_right relevant,PMF.map_const]
    simp [PMF.pure_apply]

section NativeTable

open NativeTape.Reader NativeHonestTree V19MaskCandidates

private theorem table_mem_heavy {n : ℕ} (f : Bits n → Bits d) (cut : ℕ) (jobs : Jobs)
    (node : ℕ → Option Transcript) {site : Fin sites} {z : Fin indices} {y : Bits d}
    (member : y ∈ V19SourceHeavy.table f cut jobs node site z) : V19SourceHeavy.heavy f cut y := by
  unfold V19SourceHeavy.table at member
  cases jobAt : jobs[site.val]? with
  | none => simp [jobAt] at member
  | some job =>
    cases wireAt : node job.1 with
    | none => simp [jobAt,wireAt] at member
    | some wire =>
      cases indexAt : V19LoggedCandidates.decode job.2.outputWidth z.val with
      | none => simp [jobAt,wireAt,indexAt] at member
      | some word =>
        have listed : y ∈ V19SourceHeavy.images f cut job.2 wire word := by
          rw [jobAt] at member
          have exactTable := (V19SourceHeavy.table_at f cut jobAt wireAt indexAt :
            V19SourceHeavy.table f cut jobs node site z = V19SourceHeavy.images f cut job.2 wire word)
          rwa [← exactTable, V19SourceHeavy.table, jobAt]
        exact ((V19SourceHeavy.mem_images f cut job.2 wire word y).mp listed).1

/-- On a padded slot selecting a real source, the actual prefix table
provides the compatible heavy bucket for each accepted source index. -/
theorem native_light_le {F : NativeTargetHash.Family} {width : ℕ → ℕ}
    (K : V19Grid.KeyWire F) (f : FunctionFamily width) (n : ℕ)
    (normal : (V19Grid.schedule K f).normal n = true)
    (i : Fin ((V19Grid.schedule K f).copies.count n)) (slack : ℕ) (t : Transcript)
    (R : Ops (width n) b dim sites padded estimates indices) (s : Memory dim) (slot : Fin padded)
    (realSource : slot.val < sites) (matched : R.fingerprint = fingerprint (width n) b) :
    let site : Fin sites := ⟨slot.val,realSource⟩
    let table := heavyTable K f n normal i slack t
    let light := fun y => ¬ V19SourceHeavy.heavy (f n) (cut K f n normal i slack) y
    lightMass R s slot table site light ≤
      ∑ j : Fin dim, ((R.fresh s) (some j)).toReal *
        (if R.accepted j = true ∧ light (R.image site j) then
          (table site (R.index site j)).card / (2 : ℝ)^b else 0) := by
  let site : Fin sites := ⟨slot.val,realSource⟩
  let table := heavyTable (sites := sites) (indices := indices) K f n normal i slack t
  let light := fun y => ¬ V19SourceHeavy.heavy (f n) (cut K f n normal i slack) y
  have weighted := light_le R s slot table site light matched rfl (fun j lightImage present =>
    lightImage (table_mem_heavy _ _ _ _ present))
  refine weighted.trans_eq ?_
  dsimp only [site,table,light]
  apply Finset.sum_congr rfl
  intro j _
  congr 2

end NativeTable

end
end OwfCommit.V19PhysicalFingerprint
