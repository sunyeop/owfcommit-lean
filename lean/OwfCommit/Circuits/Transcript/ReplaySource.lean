import OwfCommit.Circuits.Transcript.ReplayState

/-!
# Removing the temporary statement register from a recorded graph run

The same bank word labels the sectors before and after discarding the
statement. Postprocessing may choose the complete external log or any
finite observer, independently of how the graph run was implemented.
-/
namespace OwfCommit.TranscriptCircuit.Replay
open ClassicalInteraction VerifiedSimulation VerifierSimulation
open SequentialSoundness ArgumentReduction RelationExecution CompiledViews
open TranscriptBridge
open TranscriptBuffer (Processor relabel relabel_apply)
noncomputable section
set_option maxHeartbeats 620000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

variable {n B M d w m r : ℕ} (s : SlotBank (Fin (logSquaredRounds n)) M B) (H : Processor)

/-- A nonzero sector after returning the statement had a nonzero
preimage. A partial trace cannot create new log words. -/
theorem returned_readout {σ : JointOperator ((d*w)*M) r}
    (ok : ∀ c, sector c c σ ≠ 0 → s.Readout H c) :
    ∀ c, sector c c (returned (d := d) (w := w) σ) ≠ 0 → s.Readout H c := by
  intro c nz
  apply ok c
  intro h
  apply nz
  rw [sector_returned,ite_eq_left rfl,h,forget_zero]

/-- The return map commutes with replay, including all reference blocks. -/
theorem returned_replay (σ : JointOperator ((d*w)*M) r) (f : Fin M → Fin m) :
    returned (d := d) (w := w) (∑ c, attach (f c) (sector c c σ)) =
      ∑ c, attach (f c) (sector c c (returned (d := d) (w := w) σ)) := by
  rw [returned_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [returned_attach,sector_returned,ite_eq_left rfl]

variable {K R} (D : WitnessPreservingReduction K R)
  (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (X : TrueSample R)
  (σ : JointOperator ((X.privateDim * StatementRegister.width X.statement)*M) X.referenceDim)
  (run : ∀ {k} (δ : Update k) (b : Fin k), output A V P n (lifted D A V n X) δ b =
    ∑ c : Fin M, attach (feed δ b (s.history H c)) (sector c c σ))

local notation "τ" => returned (d := X.privateDim) (w := StatementRegister.width X.statement) σ

include run

theorem source (δ : Update m) (b : Fin m) :
    sourceReal D A V P n X δ b =
      ∑ c : Fin M, attach (feed δ b (s.history H c)) (sector c c τ) := by
  unfold sourceReal
  rw [run δ b,returned_replay]

theorem source_map (δ : Update m) (b : Fin m) :
    let f := fun c => feed δ b (s.history H c)
    (withReference (relabel X.privateDim f) X.referenceDim).apply (jointToOperator τ) =
      (sourceViews D A V P n X δ b).state false := by
  intro f
  rw [relabel_apply,source_real,source s H D A V P X σ run δ b]

theorem source_full :
    let L := logFor A V P n D X
    let f := fun c => feed L.update L.initial (s.history H c)
    (withReference (relabel X.privateDim f) X.referenceDim).apply (jointToOperator τ) =
      (fullViews A V P n D X).state false :=
  source_map s H D A V P X σ run (logFor A V P n D X).update (logFor A V P n D X).initial

theorem source_marginal :
    (withReference (OutputChannel.discard X.privateDim M) X.referenceDim).apply (jointToOperator τ) =
    ((model D (SampledHonest.programsWith A A.canonicalDilation).schedule.model).views
      P V V n X).state false := by
  let δ : Update 1 := fun _ a => a
  let b : Fin 1 := 0
  rw [← TranscriptBridge.source_marginal D A V P n X δ b,source_real,
    ← forget_discard,← forget_discard,source s H D A V P X σ run δ b,forget_sum]
  simp only [forget_attach]
  rfl

end
end OwfCommit.TranscriptCircuit.Replay
