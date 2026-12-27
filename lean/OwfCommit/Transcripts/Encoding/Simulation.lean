import OwfCommit.Transcripts.Encoding.Replay
import OwfCommit.Transcripts.Encoding.Cost

/-!
# Readout and replay of the measured buffer

Every occupied register value of the real output decodes to a transcript
of bounded cost. Any finite statistic can then be replayed directly on
the register, using the same witness-free simulator before readout.
-/
namespace OwfCommit.TranscriptBuffer.Processor
open TranscriptBridge ClassicalInteraction Matrix VerifiedSimulation
open ArgumentReduction RelationExecution OutputChannel CompiledViews
noncomputable section
set_option maxHeartbeats 540000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable (H : Processor)

theorem reads (B : ℕ) : Reads B (H.log B).decode := by
  intro es fit
  have h := H.log_exact B es fit
  change (H.log B).decode (feed (H.step B) (start B) es) = es at h
  rw [H.step_eq] at h
  exact h

variable {K R} (D : WitnessPreservingReduction K R)
  (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n : ℕ)
  (X : TrueSample R) (B : ℕ)

/-- Replacing the abstract update by the processor's NAND implementation
preserves both the real and simulated buffer views. -/
theorem measured :
    sourceViews D A V P n X (H.step B) (start B) = views D A V P n X B := by
  rw [step_eq]

/-- Every occupied sector has a successful readout at the asserted cost.
The test uses an operator on the *joint* private and reference registers. -/
theorem occupied (cap : Bounded D A V P n X B) (b : Register B)
    (nz : sector b b (real D A V P n X B) ≠ 0) :
    ∃ es, H.execute B es = b ∧ H.readAll B b = some es ∧
      (encode es).length ≤ B ∧ H.total B es ≤ H.budget B := by
  let Y := lifted D A V n X
  obtain ⟨L,fit⟩ := cap
  by_cases h : ∃ i, feed (update B) (start B) (L.events i) = b
  · obtain ⟨i,e⟩ := h
    have eq := (H.execute_eq B _).trans e
    exact ⟨_,eq,eq ▸ ((H.readAll_iff B _ _).mpr ⟨fit i,rfl⟩),fit i,H.total_le (fit i)⟩
  · exfalso
    apply nz
    have zero : sector b b (output A V P n Y (update B) (start B)) = 0 := by
      unfold TranscriptBridge.output
      rw [L.law,sector_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [sector_attach,ite_eq_right (fun x => h ⟨i,x.1.symm⟩)]
    change sector b b (returned (d := X.privateDim) (w := StatementRegister.width X.statement)
      (output A V P n Y (update B) (start B))) = 0
    rw [sector_returned,ite_eq_left rfl,zero,forget_zero]

/-- Replay any finite statistic from a fitting buffer without rerunning
the simulator. Relabeling is exact on the real joint state and cannot
increase trace distance. The cost of computing the statistic is separate. -/
theorem postprocess (cap : Bounded D A V P n X B) {m : ℕ} (δ : Update m) (a : Fin m) :
    let f := fun b : Register B => feed δ a ((H.log B).decode b)
    let result := Channel.mapViews (views D A V P n X B)
      (withReference (relabel X.privateDim f) X.referenceDim)
    result.state false = (sourceViews D A V P n X δ a).state false ∧
    result.traceDistance ≤ (views D A V P n X B).traceDistance := by
  intro f result
  refine ⟨?_,Channel.traceDistance_mapViews_le _ _⟩
  change (withReference (relabel X.privateDim f) X.referenceDim).apply
    ((sourceViews D A V P n X (update B) (start B)).state false) = _
  rw [source_real,source_real,relabel_apply,replay D A V P n X B (H.reads B) cap δ a]

end
end OwfCommit.TranscriptBuffer.Processor
