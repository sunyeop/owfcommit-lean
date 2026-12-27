import OwfCommit.Circuits.Interactions.ContinuationWatchSource

/-!
# Comparing complete decoded transcripts

The public supports may contain different unused paths. Their prefix
tables can therefore have different dimensions. Build a common table
covering all decoded values of both registers, replay it from each,
and project onto the same decoded events. Equality holds before any
normalization and includes all private and reference coordinates.
-/
namespace OwfCommit.AdaptiveVerifier.Watch

open ArgumentReduction RelationExecution ClassicalInteraction
open FrontierCircuit (Device)
open TranscriptBridge (Update Event Log feed logFor fullReal sourceReal
  sector sector_sum sector_attach attach)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000
set_option maxRecDepth 2700

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (A : Family) (P : BitProtocol) (n : ℕ) (X : TrueSample R)

local notation "L" => logFor programs A P n D X
local notation "T" => logFor Device.programs A.target P n D X
local notation "σ" => fullReal programs A P n D X
local notation "τ" => fullReal Device.programs A.target P n D X

/-- The device's complete log replays any adaptive source observer. -/
theorem replay_target {m : ℕ} (δ : Update m) (a : Fin m) :
    sourceReal D programs A P n X δ a =
      ∑ b : Fin (T).width, attach (feed δ a ((T).decode b)) (sector b b τ) :=
  (source D A P n X δ a).trans (TranscriptBridge.replay Device.programs A.target P n D X m δ a)

/-- The adaptive source log also replays any observer on the device. -/
theorem replay_source {m : ℕ} (δ : Update m) (a : Fin m) :
    sourceReal D Device.programs A.target P n X δ a =
      ∑ b : Fin (L).width, attach (feed δ a ((L).decode b)) (sector b b σ) :=
  (source D A P n X δ a).symm.trans (TranscriptBridge.replay programs A P n D X m δ a)

variable {d r : ℕ} {Z : Type} [AddCommMonoid Z]

/-- An additive readout of the full joint output chosen after reading
the complete list of events. -/
def read (W : Log) (ρ : JointOperator (d*W.width) r)
    (f : List Event → JointOperator d r →+ Z) : Z :=
  ∑ b : Fin W.width, f (W.decode b) (sector b b ρ)

private theorem read_table (W : Log) (ρ : JointOperator (d*W.width) r)
    (f : List Event → JointOperator d r →+ Z)
    (U : Finset (List Event)) (cover : ∀ b, W.decode b ∈ U) :
    let B := Log.table U
    read B (∑ b : Fin W.width, attach (feed B.update B.initial (W.decode b))
      (sector b b ρ)) f = read W ρ f := by
  intro B
  unfold read
  simp_rw [sector_sum,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let c := feed B.update B.initial (W.decode b)
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · have eq : B.decode c = W.decode b := Log.table_correct U (cover b)
    rw [eq,sector_attach]
    simp [c]
  · intro a _ ne
    rw [sector_attach,ite_eq_right (fun h => ne h.1),map_zero]

private theorem compare_tables (V W : Log)
    (ρ : JointOperator (d*V.width) r) (ξ : JointOperator (d*W.width) r)
    (f : List Event → JointOperator d r →+ Z)
    (same : ∀ (m : ℕ) (δ : Update m) (a : Fin m),
       (∑ b : Fin V.width, attach (feed δ a (V.decode b)) (sector b b ρ)) =
       (∑ b : Fin W.width, attach (feed δ a (W.decode b)) (sector b b ξ))) :
    read V ρ f = read W ξ f := by
  let U := Finset.univ.image V.decode ∪ Finset.univ.image W.decode
  let B := Log.table U
  have left (b : Fin V.width) : V.decode b ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)
  have right (b : Fin W.width) : W.decode b ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)
  exact (read_table V ρ f U left).symm.trans
    ((congrArg (fun x => read B x f) (same B.width B.update B.initial)).trans
      (read_table W ξ f U right))

/-- The prefix table used here is common to both sides and only for
the proof. The actual outputs may use different finite encodings. -/
theorem full_readout (f : List Event → JointOperator X.privateDim X.referenceDim →+ Z) :
    read L σ f = read T τ f := by
  refine compare_tables L T σ τ f ?_
  intro m δ a
  exact (TranscriptBridge.replay programs A P n D X m δ a).symm.trans (replay_target D A P n X δ a)

private def restrictTo (d r : ℕ) (test : List Event → Prop) (w : List Event) :
    JointOperator d r →+ JointOperator d r :=
  if test w then AddMonoidHom.id _ else 0

private theorem restrict_law (V : Log) (ρ : JointOperator (d*V.width) r)
    (test : List Event → Prop) :
    (∑ b : Fin V.width, if test (V.decode b) then sector b b ρ else 0) =
    read V ρ (restrictTo d r test) := by
  unfold read
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : test (V.decode b) <;> simp [restrictTo,h]

/-- Filter the complete decoded transcript by any predicate, even one
chosen after the experiment. This includes an exact event list, or any
combination of tests for missing replies, aborts and challenges. -/
theorem full_event (test : List Event → Prop) :
    (∑ b : Fin (L).width, if test ((L).decode b) then sector b b σ else 0) =
    (∑ b : Fin (T).width, if test ((T).decode b) then sector b b τ else 0) := by
  exact (restrict_law L σ test).trans
    ((full_readout D A P n X (restrictTo _ _ test)).trans (restrict_law T τ test).symm)

end
end OwfCommit.AdaptiveVerifier.Watch
