import V19PlannedVisits
import V19ScheduleRead

/-! Deterministic semantics of the canonical subtree interleaving. -/
namespace OwfCommit.V19PlannedRead

open ClassicalInteraction InterleavedHiding NativeHonestTree NativeSubtreeHiding InteractiveHashing
open V19PlannedVisits V19NodeProtocol
open V19SubtreeWire (history)
open scoped Classical
noncomputable section

variable {I X Y : Type} [DecidableEq I] {bound : ℕ}

theorem length_of_some {s : I → Protocol X Y (WireWord bound)} (P : Scheduled s)
    (todo : List I) (order : follows P todo) (x : I → X) (wire : Transcript) (out : I → Y)
    (complete : V19ScheduleRead.read P x wire = some out) : wire.length = todo.length := by
  induction P generalizing todo wire with
  | abort => simp [V19ScheduleRead.read] at complete
  | done finish =>
    cases todo with
    | cons => exact False.elim order
    | nil => cases wire <;> simp_all [V19ScheduleRead.read]
  | exchange s i msg localNext legal next ih =>
    cases todo with
    | nil => exact False.elim order
    | cons j todo =>
      rcases wire with _ | ⟨⟨sent,reply⟩,rest⟩
      · simp [V19ScheduleRead.read] at complete
      simp only [V19ScheduleRead.read] at complete
      split at complete
      · exact congrArg Nat.succ (ih _ _ todo (order.2 ..) rest complete)
      · contradiction

/-- A complete physically ordered schedule gives the prescribed tuple
exactly when every child completes on its own projected raw history. -/
theorem read_iff_projected {s : I → Protocol X Y (WireWord bound)} (P : Scheduled s)
    (todo : List I) (order : follows P todo) (x : I → X) (wire : Transcript)
    (full : wire.length = todo.length) (out : I → Y) :
    V19ScheduleRead.read P x wire = some out ↔ ∀ i, observe (x i) (s i)
      (flattenWire (history i todo wire)) = .done (out i) := by
  induction P generalizing todo wire with
  | abort s =>
    have invalid : ∃ i, s i = .abort := by
      cases todo with
      | nil => exact order
      | cons i todo => exact ⟨i,order⟩
    obtain ⟨i,bad⟩ := invalid
    constructor
    · simp [V19ScheduleRead.read]
    · intro all
      have never := all i
      simp [bad, observe] at never
  | done finish =>
    cases todo with
    | cons => exact False.elim order
    | nil =>
      have noPackets : wire = [] := List.length_eq_zero_iff.mp full
      subst wire
      simp [V19ScheduleRead.read, history, flattenWire, observe, funext_iff]
  | exchange s i msg localNext legal next ih =>
    cases todo with
    | nil => exact False.elim order
    | cons j todo =>
      obtain ⟨same,restOrder⟩ := order
      subst j
      rcases wire with _ | ⟨⟨sent,reply⟩,rest⟩
      · simp at full
      have restFull : rest.length = todo.length := Nat.succ.inj full
      let a := msg (x i)
      let b := WireWord.encode bound reply
      by_cases good : WireWord.wire a = sent ∧ reply.length ≤ bound
      · have sentEq : sent = WireWord.wire a := good.1.symm
        have nextRead := ih a b todo (restOrder a b) rest restFull
        have shift (j : I) : observe (x j) (s j) (flattenWire (history j (i::todo) ((sent,reply)::rest))) =
            observe (x j) (Function.update s i (localNext a b) j) (flattenWire (history j todo rest)) := by
          by_cases own : j = i
          · subst j
            simp [history, flattenWire, legal, observe, sentEq, good.2, a, b]
          · simp [history, Ne.symm own, Function.update_of_ne own]
        simp only [V19ScheduleRead.read, show msg (x i) = a from rfl, good, and_self, ite_true]
        rw [nextRead]
        simp_rw [shift]
      · have bad : observe (x i) (s i) (flattenWire (history i (i::todo) ((sent,reply)::rest))) = .abort := by
          rw [legal]
          simp only [history, ite_true, flattenWire, observe]
          by_cases matchWord : sent = WireWord.wire a
          · have wide : ¬reply.length ≤ bound := fun h => good ⟨matchWord.symm,h⟩
            simp [a] at matchWord
            simp [matchWord, wide]
          · have ne : sent ≠ WireWord.wire (msg (x i)) := matchWord
            simp [ne]
        constructor
        · simp [V19ScheduleRead.read, a, good]
        · intro all
          have no := all i
          rw [bad] at no
          contradiction

private def finish {k : ℕ} (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    (seed : Bits N.seedWidth) (suffix : Transcript) (z : I → Bits k) : Observation (Bits N.outputWidth) :=
  readProgress (N.label (pack z) seed) (N.localRun (pack z) seed suffix)

/-- On a full child wire followed by any parent prefix, the composite
protocol exactly observes the native parent on its packed child readout. -/
theorem observe_compose {k : ℕ} (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    (fits : 7*N.inputWidth ≤ bound) {s : I → Protocol X (Bits k) (WireWord bound)}
    (P : Scheduled s) (todo : List I) (order : follows P todo)
    (x : V19SubtreeStep.Tape I X N) (wire suffix : Transcript) (full : wire.length = todo.length) :
    observe x (V19SubtreeStep.compose N pack P) (flattenWire (wire ++ suffix)) =
      (V19ScheduleRead.read P x.1 wire).elim .abort (finish N pack x.2 suffix) := by
  induction P generalizing todo wire with
  | abort s => simp [V19SubtreeStep.compose, V19ScheduleRead.read, observe]
  | done out =>
    cases todo with
    | cons => exact False.elim order
    | nil =>
      have empty : wire = [] := List.length_eq_zero_iff.mp full
      subst wire
      exact observe_nativeOn N fits (fun x : V19SubtreeStep.Tape I X N =>
        (pack (fun i => out i (x.1 i)), x.2)) x suffix
  | exchange s i msg localNext legal next ih =>
    cases todo with
    | nil => exact False.elim order
    | cons j todo =>
      obtain ⟨same,restOrder⟩ := order
      subst j
      rcases wire with _ | ⟨⟨sent,reply⟩,rest⟩
      · simp at full
      have restFull : rest.length = todo.length := Nat.succ.inj full
      let a := msg (x.1 i)
      let b := WireWord.encode bound reply
      by_cases good : WireWord.wire a = sent ∧ reply.length ≤ bound
      · have sentEq : sent = WireWord.wire a := good.1.symm
        simp only [V19SubtreeStep.compose, List.cons_append, flattenWire, observe, V19ScheduleRead.read,
          show msg (x.1 i) = a from rfl, sentEq, good.2, ite_true, and_self]
        exact ih a b todo (restOrder a b) rest restFull
      · by_cases matchWord : sent = WireWord.wire a
        · have wide : ¬reply.length ≤ bound := fun h => good ⟨matchWord.symm,h⟩
          simp [V19SubtreeStep.compose, observe, flattenWire, V19ScheduleRead.read, matchWord, wide, a]
        · have ne : WireWord.wire a ≠ sent := fun eq => matchWord eq.symm
          simp [V19SubtreeStep.compose, observe, flattenWire, V19ScheduleRead.read, matchWord, ne, a]

end
end OwfCommit.V19PlannedRead
