import OwfCommit.Machines.UniformWordMachine

/-! An accumulating execution of the actual uniform Boolean transducer.
The clock stops at the first halt, and output bits are accumulated in reverse order. -/
namespace OwfCommit.ReversibleTransducerSemantics

open UniformWordMachine

structure Snapshot (P : Program) where
  label : Option (Fin (P.extraLabels+1))
  cells : Vector (List Bool) (P.extraStacks+1)
  revOutput : List Bool
  steps : ℕ

namespace Snapshot

def ofConfig {P : Program} (cfg : Config P) (revOutput : List Bool) (steps : ℕ) : Snapshot P :=
  ⟨some cfg.label, cfg.cells, revOutput, steps⟩

def start (P : Program) (input : List Bool) : Snapshot P :=
  ofConfig (P.start input) [] 0

/-- Execute one original instruction, or hold a stopped configuration. -/
def tick (P : Program) (S : Snapshot P) : Snapshot P :=
  match S.label with
  | none => S
  | some label =>
    match P.step ⟨label, S.cells⟩ with
    | .halt => { S with label := none, steps := S.steps+1 }
    | .advance next emitted => ofConfig next (emitted.elim S.revOutput (· :: S.revOutput)) (S.steps+1)

def result {P : Program} (S : Snapshot P) : Option Result :=
  match S.label with
  | none => some ⟨S.revOutput.reverse, S.steps⟩
  | some _ => none

theorem tick_halted {P : Program} {S : Snapshot P} (halted : S.label = none) : tick P S = S := by
  simp [tick, halted]

theorem tick_halt {P : Program} {cfg : Config P} (revOutput : List Bool) (steps : ℕ)
    (halted : P.step cfg = .halt) :
    tick P (ofConfig cfg revOutput steps) = ⟨none, cfg.cells, revOutput, steps+1⟩ := by
  cases cfg
  simp [tick, ofConfig, halted]

theorem tick_advance {P : Program} {cfg next : Config P} {emitted : Option Bool}
    (revOutput : List Bool) (steps : ℕ) (advanced : P.step cfg = .advance next emitted) :
    tick P (ofConfig cfg revOutput steps) = ofConfig next (emitted.elim revOutput (· :: revOutput)) (steps+1) := by
  cases cfg
  simp [tick, ofConfig, advanced]

theorem iterate_halted {P : Program} {S : Snapshot P} (halted : S.label = none) (fuel : ℕ) :
    (tick P)^[fuel] S = S := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Function.iterate_succ_apply, tick_halted halted, ih]

/-- A continued run returns the old output prefix and adds to the old clock. -/
theorem iterate_result (P : Program) (fuel : ℕ) (cfg : Config P) (revOutput : List Bool) (steps : ℕ) :
    ((tick P)^[fuel] (ofConfig cfg revOutput steps)).result =
      (P.eval fuel cfg).map fun later => ⟨revOutput.reverse ++ later.output, steps+later.steps⟩ := by
  induction fuel generalizing cfg revOutput steps with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply, Program.eval]
    cases op : P.step cfg with
    | halt =>
      rw [tick_halt revOutput steps op, iterate_halted (by rfl)]
      simp [result]
    | advance next emitted =>
      rw [tick_advance revOutput steps op, ih]
      cases ev : P.eval fuel next <;> cases emitted <;>
        simp [ev, Result.prepend, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

theorem result_run (P : Program) (fuel : ℕ) (input : List Bool) :
    ((tick P)^[fuel] (start P input)).result = P.run fuel input := by
  rw [start, iterate_result, Program.run]
  cases P.eval fuel (P.start input) with
  | none => rfl
  | some out => cases out; simp

/-- The real instruction changes any individual stack by at most one push. -/
theorem advance_cells_length {P : Program} {cfg next : Config P} {emitted : Option Bool}
    (advanced : P.step cfg = .advance next emitted) (i : Fin (P.extraStacks+1)) :
    (next.cells[i.val]'i.isLt).length ≤ (cfg.cells[i.val]'i.isLt).length+1 := by
  cases op : P.table[cfg.label.val]'cfg.label.isLt with
  | halt => simp [Program.step, op] at advanced
  | jump label =>
    simp only [Program.step, op] at advanced
    injection advanced with hnext _
    subst next
    simp
  | push stack bit label =>
    simp only [Program.step, op] at advanced
    injection advanced with hnext _
    subst next
    change ((cfg.cells.set stack.val (bit :: cfg.cells[stack.val]'stack.isLt) stack.isLt)[i.val]'i.isLt).length ≤ _
    rw [Vector.getElem_set]
    split <;> simp_all
  | pop stack empty zero one =>
    cases contents : cfg.cells[stack.val]'stack.isLt with
    | nil =>
      simp only [Program.step, op, contents] at advanced
      injection advanced with hnext _
      subst next
      simp
    | cons bit rest =>
      simp only [Program.step, op, contents] at advanced
      injection advanced with hnext _
      subst next
      change ((cfg.cells.set stack.val rest stack.isLt)[i.val]'i.isLt).length ≤ _
      rw [Vector.getElem_set]
      split
      · simp_all
        omega
      · simp
  | emit bit label =>
    simp only [Program.step, op] at advanced
    injection advanced with hnext _
    subst next
    simp

theorem tick_cells_length {P : Program} (S : Snapshot P) (i : Fin (P.extraStacks+1)) :
    ((tick P S).cells[i.val]'i.isLt).length ≤ (S.cells[i.val]'i.isLt).length+1 := by
  cases live : S.label with
  | none => simp [tick, live]
  | some label =>
    cases op : P.step ⟨label, S.cells⟩ with
    | halt => simp [tick, live, op]
    | advance next emitted => simpa [tick, live, op, ofConfig] using advance_cells_length op i

theorem tick_steps {P : Program} (S : Snapshot P) :
    (tick P S).steps = S.steps + if S.label.isSome then 1 else 0 := by
  cases live : S.label with
  | none => simp [tick, live]
  | some label => cases op : P.step ⟨label, S.cells⟩ <;> simp [tick, live, op, ofConfig]

theorem tick_revOutput_length {P : Program} (S : Snapshot P) :
    (tick P S).revOutput.length ≤ S.revOutput.length+1 := by
  cases live : S.label with
  | none => simp [tick, live]
  | some label =>
    cases op : P.step ⟨label, S.cells⟩ with
    | halt => simp [tick, live, op]
    | advance next emitted => cases emitted <;> simp [tick, live, op, ofConfig]

theorem tick_revOutput_le_steps {P : Program} (S : Snapshot P) (bound : S.revOutput.length ≤ S.steps) :
    (tick P S).revOutput.length ≤ (tick P S).steps := by
  cases live : S.label with
  | none => simpa [tick, live] using bound
  | some label =>
    rw [tick_steps]
    simpa [live] using (tick_revOutput_length S).trans (Nat.add_le_add_right bound 1)

/-- At every round each stack fits the input size plus the round count, and
the output fits the number of instructions executed. -/
theorem iterate_bounds (P : Program) (fuel : ℕ) (input : List Bool) :
    let S := (tick P)^[fuel] (start P input)
    (∀ i : Fin (P.extraStacks+1), (S.cells[i.val]'i.isLt).length ≤ input.length+fuel) ∧
      S.revOutput.length ≤ S.steps ∧ S.steps ≤ fuel := by
  induction fuel with
  | zero =>
    refine ⟨fun i => ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [Function.iterate_zero, id_eq, start, ofConfig, Program.start, Vector.getElem_ofFn, Nat.add_zero]
    split <;> simp
  | succ fuel ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    refine ⟨fun i => (tick_cells_length _ i).trans (Nat.add_le_add_right (ih.1 i) 1),
      tick_revOutput_le_steps _ ih.2.1, ?_⟩
    have bound := ih.2.2
    rw [tick_steps]
    split <;> omega

end Snapshot
end OwfCommit.ReversibleTransducerSemantics
