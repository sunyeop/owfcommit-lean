import V19CHVPivotColumnsNative
import V19CHVQuerySupport

/-! The chronological outcomes span every row query, including operations
that mix the receiver row in superposition and use the adjoint sender. -/
namespace OwfCommit.V19CHVPivotColumnsSupport

open ClassicalInteraction Matrix NativeSenderOpening RewindCircuit V19HeavyParentInstrument
open V19CHVQueryExecution V19CHVPivotColumnsNative V19CHVWireOracle
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19CHVQueryExecution.includeBasis OwfCommit.V19CHVQueryExecution.placeRecord
  from V19CHVQueryExecution

variable {Y : Type} [Fintype Y] (C : Circuit) (live : Transcript → Bool) (offset pos : ℕ)
  (q : Coordinate C) (row : Y → Message)

abbrev rows (y : Y) := bit C live offset pos q (row y)

local notation "P" => rows C live offset pos q row
local notation "time" => (offset+2*pos)
private abbrev chrono (y : Y) := Chronological C live time q (row y)
private abbrev embedRecord (y : Y) := recordEmbedding C live time q (row y)

/-- Exactly one blank and one coordinate for each chronological report
at each receiver row. Failure reports retain their own coordinates. -/
def keep : Sender P → Prop
  | (_,none) => True
  | (_,some ⟨y,z,k⟩) => ∃ p : chrono C live offset pos q row y,
      embedRecord C live offset pos q row y p = some ⟨z,k⟩

omit [Fintype Y] in
private theorem keep_place (y : Y) (r : InstrumentDilation.Record (P y).instrument)
    (i j : Fin C.memory)
    (nz : InstrumentDilation.embed (P y).instrument
      (InstrumentDilation.coordinate (P y).instrument (i,r)) j ≠ 0) :
    keep C live offset pos q row (place P y (InstrumentDilation.coordinate (P y).instrument (i,r))) := by
  change keep C live offset pos q row ((Function.Embedding.refl (Fin C.memory)).prodMap
    (OwfCommit.V19CHVQueryExecution.placeRecord P y)
    ((InstrumentDilation.coordinate (P y).instrument).symm
      (InstrumentDilation.coordinate (P y).instrument (i,r))))
  rw [Equiv.symm_apply_apply]
  rcases r with _ | ⟨z,k⟩
  · trivial
  · have entry := initialized_entry C live time q (row y) i j (some ⟨z,k⟩)
    cases found : decodeRecord C live time q (row y) (some ⟨z,k⟩) with
    | none => exact (nz (entry.trans (by rw [found]))).elim
    | some p => exact ⟨p,recordEmbedding_decode C live time q (row y) _ p found⟩

omit [Fintype Y] in
theorem covers (i : Sender P) (h : V19CHVQuerySupport.support P i) :
    keep C live offset pos q row i := by
  by_contra absent
  rcases h with ⟨j,nz⟩ | ⟨y,j,nz⟩
  · have diff : i ≠ (j,none) := fun same => absent (same ▸ True.intro)
    apply nz
    exact ite_eq_right diff
  · apply nz
    unfold V19CHVQueryReflection.columns
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases same : i = place P y x
    · subst i
      obtain ⟨⟨v,r⟩,rfl⟩ := (InstrumentDilation.coordinate (P y).instrument).surjective x
      have zero : InstrumentDilation.embed (P y).instrument
          (InstrumentDilation.coordinate (P y).instrument (v,r)) j = 0 := by
        by_contra nz
        exact absent (keep_place C live offset pos q row y r v j nz)
      rw [zero,mul_zero]
    · simp [OwfCommit.V19CHVQueryExecution.includeBasis,same]

/-- Every native oracle word runs inside the chronological subspace. -/
theorem word_restrict (code : List (Query Y)) :
    evalWord P code * V19CHVQuerySupport.rows P (keep C live offset pos q row) =
      V19CHVQuerySupport.rows P (keep C live offset pos q row) *
        V19CHVQuerySupport.word P (keep C live offset pos q row) code :=
  V19CHVQuerySupport.word_restrict P _ (covers C live offset pos q row) code

omit row [Fintype Y] in
theorem triangular_word_restrict (w : ℕ) (code : List (Query (Bits w))) :
    let row := InteractiveHashing.encodeRow (n := w) pos
    let sender := V19CHVCoherentRow.rowProgram C live offset pos w q
    let K := keep C live offset pos q row
    evalWord sender code * V19CHVQuerySupport.rows sender K =
      V19CHVQuerySupport.rows sender K * V19CHVQuerySupport.word sender K code :=
  word_restrict C live offset pos q (InteractiveHashing.encodeRow pos) code

end
end OwfCommit.V19CHVPivotColumnsSupport
