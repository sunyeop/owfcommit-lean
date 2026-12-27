import OwfCommit.Recording.Estimates.UniformEstimateActiveCMSZ
import OwfCommit.Recording.RecorderRepairCost

/-! Relabel the root partition by the finite records used in the state
repair theorem. The extra two outcomes are genuine failure and a string
outside the candidate set. -/
namespace OwfCommit.RootCoarseRead

open Matrix ClassicalInteraction ProverInstruments SourceStopExecution SourceStopExecution.Recorder
open UniformEstimateRepair UniformEstimateActiveCMSZ HeavySourceRepairLaw
open HeavySourceEstimate.FixedSeed SourceRootReadout
open scoped Classical
noncomputable section

variable {A : Type} [DecidableEq A] (S : Finset A)
abbrev Bin := Record (S.card+1) 1

private def rank : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)

def encode : Option A → Bin S
  | none => some (0,0)
  | some a => if h : a ∈ S then some ((rank S ⟨a,h⟩).succ,0) else none

def decode : Bin S → Option (Option A)
  | none => none
  | some (i,_) => Fin.cases (some none) (fun j => some (some ((rank S).symm j).val)) i

theorem decode_injective : Function.Injective (decode S) := by
  have left : ∀ z : Bin S, ((decode S z).bind (encode S)) = z := by
    rintro (_ | ⟨i,j⟩)
    · rfl
    · have eq : j = 0 := Subsingleton.elim _ _
      subst j
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [decode,encode]
  exact fun a b eq => (left a).symm.trans ((congrArg (fun z => Option.bind z (encode S)) eq).trans (left b))

theorem decode_encode (o : Option A) :
    decode S (encode S o) = GroupedRepair.group (RecorderRepairCost.keep S) o := by
  cases o with
  | none => rfl
  | some a =>
      by_cases h : a ∈ S <;> simp [decode,encode,h,GroupedRepair.group,RecorderRepairCost.keep]

omit [DecidableEq A] in
theorem bin_card : Fintype.card (Bin S) = S.card+2 := by simp [Bin,Record,Nat.add_assoc]

section Relabel

open private OwfCommit.GroupedRepair.select OwfCommit.GroupedRepair.prob from OwfCommit.Recording.GroupedRepair

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {m r : ℕ}
  (U : unitaryGroup (Fin m) ℂ) (read : Fin m → Y) (tag : Y → Z) (inj : Function.Injective tag)
  (fix : Operator m → Instrument Unit m) (guess : Instrument Bool m)

include inj
omit [Fintype Y] [Fintype Z] in
private theorem relabel_project (y : Y) :
    GroupedRepair.projector U (tag ∘ read) (tag y) = GroupedRepair.projector U read y := by
  unfold GroupedRepair.projector OwfCommit.GroupedRepair.select
  simp only [Function.comp_apply,inj.eq_iff]

omit [Fintype Y] [Fintype Z] [DecidableEq Y] inj in
private theorem missing_project (z : Z) (outside : ∀ y, tag y ≠ z) :
    GroupedRepair.projector U (tag ∘ read) z = 0 := by
  unfold GroupedRepair.projector OwfCommit.GroupedRepair.select
  simp [Function.comp_apply,outside]

/-- Injective relabelling preserves all weighted repair outputs, including
zero-probability bins whose projectors vanish. -/
theorem score_relabel (ρ : JointOperator m r) :
    GroupedRepair.score U (tag ∘ read) fix guess ρ = GroupedRepair.score U read fix guess ρ := by
  let f := fun z => OwfCommit.GroupedRepair.prob guess true (GroupedRepair.repaired U (tag ∘ read) fix z ρ)
  change ∑ z, f z = _
  have sumOn : ∑ z ∈ Finset.univ.image tag, f z = ∑ z, f z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ absent
    have outside : ∀ y, tag y ≠ z := fun y eq => absent (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,eq⟩)
    simp only [f,GroupedRepair.repaired,GroupedRepair.measure_branch,missing_project U read tag z outside,
      map_zero,Matrix.zero_mul,InstrumentComposition.branch_zero,
      OwfCommit.GroupedRepair.prob,Matrix.trace_zero,Complex.zero_re]
  rw [← sumOn,Finset.sum_image (fun _ _ _ _ eq => inj eq)]
  unfold GroupedRepair.score
  apply Finset.sum_congr rfl
  intro y _
  simp only [f,GroupedRepair.repaired,GroupedRepair.measure_branch,relabel_project U read tag inj]

end Relabel

/-- Grouping with the candidate list yields exactly the score of the
encoded read, with the same projector-controlled recovery in every bin. -/
theorem score_eq {m r : ℕ} (U : unitaryGroup (Fin m) ℂ) (read : Fin m → Option A)
    (fix : Operator m → Instrument Unit m) (guess : Instrument Bool m) (ρ : JointOperator m r) [Fintype A] :
    GroupedRepair.score U (GroupedRepair.group (RecorderRepairCost.keep S) ∘ read) fix guess ρ =
      GroupedRepair.score U (encode S ∘ read) fix guess ρ := by
  have labels : GroupedRepair.group (RecorderRepairCost.keep S) ∘ read = decode S ∘ (encode S ∘ read) :=
    funext fun x => (decode_encode S (read x)).symm
  rw [labels]
  exact score_relabel U (encode S ∘ read) (decode S) (decode_injective S) fix guess ρ

section Kernel
variable {m e : ℕ} (I : Instrument (Option (Fin e)) m) (U : unitaryGroup (Fin m) ℂ)
  (read : Fin m → Option A) (value : Option (Fin e) → ℝ) (N : ℕ)

private def base : Operations 1 1 m e 1 (S.card+1) 1 Unit where
  estimate := I
  lookahead := U
  accepted a := (encode S (read a)).isSome
  index _ a := ((encode S (read a)).map Prod.fst).getD 0
  image _ _ := ()
  heavy _ _ := ∅
  fingerprint _ _ := 0
  repair _ _ _ _ := TrialDilation.halt true m

/-- Use one fixed source slot and seed to run the root's grouped read
with its chosen estimator, observed projector and finite repair cutoff. -/
def operations : Operations 1 1 m e 1 (S.card+1) 1 Unit :=
  let R := base S I U read
  { R with repair := sourceRepair R value (PublicRepairSchedule.η N/2) N }

local notation "R" => (operations S I U read value N)

theorem read_eq : (R).read 0 0 = encode S ∘ read := by
  funext x
  change (if _ : (0 : Fin 1).val < 1 then
    (if (encode S (read x)).isSome = true then
      some (((encode S (read x)).map Prod.fst).getD 0,(0 : Fin 1)) else none) else none) = _
  simp only [Fin.val_zero,Nat.zero_lt_one,dite_eq_left,Function.comp_apply]
  rcases eq : encode S (read x) with _ | ⟨i,j⟩
  · rfl
  · rw [Subsingleton.elim j 0]
    rfl

theorem repair_eq (a : Fin e) (z : Bin S) :
    (R).repair a 0 0 z = sourceRepair R value (PublicRepairSchedule.η N/2) N a 0 0 z := rfl

theorem repair_gate (a : Fin e) (z : Bin S) :
    (R).repair a 0 0 z = repair I (damage U (encode S ∘ read) z)
      (fun next => decide (|value next-value (some a)| ≤ PublicRepairSchedule.η N/2)) N := by
  rw [repair_eq,sourceRepair,read_eq]
  rfl

theorem tail (H : AnalyticRepair N) (positive : 0 < N) (inj : Function.Injective (fun j => value (some j)))
    (total : ∀ ρ, Quantum.law I ρ none = 0)
    (repeated : ∀ ρ, eventProb (terminalPair R ⟨true,ρ⟩) (fun a =>
      PublicRepairSchedule.η N/2 < |value a.1-value a.2|) ≤ PublicRepairSchedule.δ N)
    (ρ : State m) :
    eventProb (repairedPairSeed R ⟨true,ρ⟩ 0 0) (fun a => PublicRepairSchedule.η N < |value a.1-value a.2|) ≤
      PublicRepairSchedule.failure (S.card+2) N := by
  have bound := H R value 0 0 positive inj total repeated (repair_eq S I U read value N) ρ
  simpa only [show Fintype.card (Record (S.card+1) 1) = S.card+2 from bin_card S,Nat.cast_add,Nat.cast_ofNat] using bound

end Kernel
end
end OwfCommit.RootCoarseRead
