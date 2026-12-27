import OwfCommit.Transcripts.Simulation.Full
import OwfCommit.Transcripts.Encoding.Channel

/-!
# Arbitrary final labels of replayable transcripts

Two finite registers that replay all online observers agree after any
finite labeling of their decoded event lists. For the proof, one prefix
table covers the full image of each decoder, even at unused words.
The table is only a separating observer in the argument. It is absent
from the postprocessing on the given register.
-/
namespace OwfCommit.TranscriptCircuit.Replay
open ClassicalInteraction VerifiedSimulation RelationExecution ArgumentReduction
open CompiledViews TranscriptBridge
open TranscriptBuffer (relabel relabel_apply)
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

variable {d r m k : ℕ}

private def classify (f : Fin k → Fin m) (σ : JointOperator (d*k) r) :
    JointOperator (d*m) r :=
  ∑ c : Fin k, attach (f c) (sector c c σ)

private theorem classify_table (U : Finset (List Event)) (p : Fin k → List Event)
    (σ : JointOperator (d*k) r) (covers : ∀ c, p c ∈ U) (g : List Event → Fin m) :
    let T := Log.table U
    classify (g ∘ T.decode) (classify (fun c => feed T.update T.initial (p c)) σ) =
      classify (g ∘ p) σ := by
  intro T
  unfold classify
  simp_rw [sector_sum,attach_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  let i := feed T.update T.initial (p c)
  have eq : T.decode i = p c := Log.table_correct U (covers c)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [sector_attach,ite_eq_left ⟨rfl,rfl⟩,Function.comp_apply,eq]
    rfl
  · intro j _ ne
    rw [sector_attach,ite_eq_right (fun h => ne h.1)]
    simp [attach]

private theorem classify_sector (f : Fin k → Fin m) (σ : JointOperator (d*k) r) (a : Fin m) :
    sector a a (classify f σ) = ∑ c : Fin k with f c = a, sector c c σ := by
  rw [classify,sector_sum,Finset.sum_filter]
  simp only [sector_attach,and_self,eq_comm]

variable {K R} (D : WitnessPreservingReduction K R) (A : NativePrograms) (V : A.Verifier)
  (P : BitProtocol) (n : ℕ) (X : TrueSample R) (M : ℕ) (read : Fin M → List Event)
  (τ : JointOperator (X.privateDim*M) X.referenceDim)
  (replays : ∀ {k} (δ : Update k) (b : Fin k), sourceReal D A V P n X δ b =
    ∑ c : Fin M, attach (feed δ b (read c)) (sector c c τ))

include replays

/-- Equality before flattening the joint private and reference coordinates.
The two decoders need not be injective or have the same image. -/
theorem labels_joint (g : List Event → Fin m) :
    (∑ c : Fin M, attach (g (read c)) (sector c c τ)) =
      ∑ j : Fin (logFor A V P n D X).width,
        attach (g ((logFor A V P n D X).decode j)) (sector j j (fullReal A V P n D X)) := by
  let L := logFor A V P n D X
  let U := Finset.univ.image read ∪ Finset.univ.image L.decode
  let T := Log.table U
  have left (c) : read c ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem read (Finset.mem_univ c))
  have right (j) : L.decode j ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem L.decode (Finset.mem_univ j))
  have same : classify (fun c => feed T.update T.initial (read c)) τ =
      classify (fun j => feed T.update T.initial (L.decode j)) (fullReal A V P n D X) :=
    (replays T.update T.initial).symm.trans
      (TranscriptBridge.replay A V P n D X T.width T.update T.initial)
  exact (classify_table U read τ left g).symm.trans
    ((congrArg (classify (g ∘ T.decode)) same).trans
      (classify_table U L.decode _ right g))

/-- A finite statistic chosen after the run preserves the entire joint
state of the canonical full record, including reference correlations. -/
theorem labels (g : List Event → Fin m) :
    (withReference (relabel X.privateDim (g ∘ read)) X.referenceDim).apply (jointToOperator τ) =
      (withReference (relabel X.privateDim (g ∘ (logFor A V P n D X).decode))
        X.referenceDim).apply ((fullViews A V P n D X).state false) := by
  rw [full_real,relabel_apply,relabel_apply]
  exact congrArg jointToOperator (labels_joint D A V P n X M read τ replays g)

/-- Sum all unnormalized branches with the same label on each side. -/
theorem label_sector (g : List Event → Fin m) (a : Fin m) :
    (∑ c : Fin M with g (read c) = a, sector c c τ) =
      ∑ j : Fin (logFor A V P n D X).width with g ((logFor A V P n D X).decode j) = a,
        sector j j (fullReal A V P n D X) := by
  rw [← classify_sector (fun c => g (read c)) τ a,
    ← classify_sector (fun j => g ((logFor A V P n D X).decode j)) (fullReal A V P n D X) a]
  exact congrArg (sector a a) (labels_joint D A V P n X M read τ replays g)

/-- Equality for one exact chronological list of events. This includes
lists outside the support and does not condition on positive probability. -/
theorem event_sector (es : List Event) :
    (∑ c : Fin M with read c = es, sector c c τ) =
      ∑ j : Fin (logFor A V P n D X).width with (logFor A V P n D X).decode j = es,
        sector j j (fullReal A V P n D X) := by
  let g : List Event → Fin 2 := fun t => if t = es then 1 else 0
  simpa [g] using label_sector D A V P n X M read τ replays g 1

end
end OwfCommit.TranscriptCircuit.Replay
