import V19AdaptiveOpcodeExecution

/-! All instruction positions share one immutable byte stream. A marker
bit at a fixed position enables decoding immediately after that position.
The data gates execute in the order of the bytes. -/
namespace OwfCommit.V19AdaptiveOpcodeSlots

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19AdaptiveInstructionLayerDictionary (instructions entry)
open V19AdaptiveInstructionLayer (sector selected)
open V19AdaptiveOpcode (Count tests)
open V19AdaptiveOpcodeExecution (guarded)
open V19ReversibleTransducerLogic (Test eval)
open V19OpeningControlledGate (Word)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def remaining {m : ℕ} (k : Fin m) := m-(k.val+1)

def source {m : ℕ} (k : Fin m) : Fin (remaining k) ↪ Fin (m+m) where
  toFun i := Fin.castAdd m ⟨k.val+1+i.val,by have h := i.isLt; unfold remaining at h; omega⟩
  inj' i j h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def flag {m : ℕ} (k : Fin m) : Fin (m+m) := Fin.natAdd m k

private theorem distinct {m : ℕ} (k : Fin m) (i : Fin (remaining k)) : flag k ≠ source k i := by
  intro eq
  have v := congrArg Fin.val eq
  change m+k.val = k.val+1+i.val at v
  have h := i.isLt
  unfold remaining at h
  omega

def liftTest {m : ℕ} (k : Fin m) (t : Test (remaining k)) : Test (m+m) where
  literals := (flag k,true) :: t.literals.map (fun lit => (source k lit.1,lit.2))
  nodup := by
    simp only [List.map_cons,List.map_map]
    apply List.Nodup.cons
    · intro mem
      obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
      exact distinct k x.1 eq.symm
    · simpa only [List.map_map,Function.comp_def] using t.nodup.map (source k).injective

theorem liftTest_eval {m : ℕ} (k : Fin m) (t : Test (remaining k)) (p : Bits (m+m)) :
    (liftTest k t).eval p = (p (flag k) && t.eval (p ∘ source k)) := by
  simp [Test.eval,liftTest,List.all_map,Function.comp_def]

def conditions (q : ℕ) {m : ℕ} (k : Fin m) (i : Fin (Count q)) :=
  (tests q (remaining k) i).map (liftTest k)

theorem condition_value (q : ℕ) {m : ℕ} (k : Fin m) (i : Fin (Count q)) (p : Bits (m+m)) :
    eval (conditions q k i) p = (p (flag k) && eval (tests q (remaining k) i) (p ∘ source k)) := by
  unfold conditions
  generalize tests q (remaining k) i = ts
  induction ts with
  | nil => simp [eval]
  | cons t ts ih =>
    simp only [List.map_cons,eval,liftTest_eval,ih]
    cases p (flag k) <;> simp

def slot (q : ℕ) {m : ℕ} (k : Fin m) : Word (q+(m+m)+2) :=
  (List.finRange (Count q)).flatMap fun i => guarded (conditions q k i) (entry q i)

def word (q m : ℕ) : Word (q+(m+m)+2) := (List.finRange m).flatMap (slot q)

private theorem flat_length_le {α β : Type} (xs : List α) (F : α → List β) (c : ℕ)
    (h : ∀ x, (F x).length ≤ c) : (xs.flatMap F).length ≤ c*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (h x) ih).trans_eq (Nat.add_comm _ _)

theorem word_length (q m : ℕ) : (word q m).length ≤
    ((2*(2*(5+3*q)+(5+3*q+1)^3)+64)*(2*(3*q+q*q+q*(q*q))))*m := by
  let cost := 2*(5+3*q)+(5+3*q+1)^3
  have bound (k : Fin m) (i : Fin (Count q)) :
      (V19AdaptiveOpcodeExecution.toggleFor q (conditions q k i)).length ≤ cost := by
    have len : (conditions q k i).length ≤ 1 := by
      simpa [conditions] using V19AdaptiveOpcode.at_most_one q (remaining k) i
    have h := V19ReversibleTransducerLogic.word_length (V19AdaptiveOpcodeExecution.layout q (m+m))
      (fun _ => conditions q k i) (5+3*q) (fun _ t inside => by
        obtain ⟨u,member,rfl⟩ := List.mem_map.mp inside
        have ub := V19AdaptiveOpcode.operands_bounded q (remaining k) i u member
        simp only [liftTest,List.length_cons,List.length_map]
        omega)
    rw [Fintype.sum_unique] at h
    exact (h.trans (Nat.mul_le_mul_left _ len)).trans_eq (Nat.mul_one _)
  have one (k : Fin m) (i : Fin (Count q)) : (guarded (conditions q k i) (entry q i)).length ≤ 2*cost+64 := by
    have c := V19OpeningNativeControl.word_length (V19CHVStartupWirePadding.padWord (m+m) (entry q i))
    simp only [V19CHVStartupWirePadding.padWord_length,entry,List.length_cons,List.length_nil] at c
    simp only [guarded,entry,List.length_append]
    have b := bound k i
    omega
  have perSlot (k : Fin m) : (slot q k).length ≤ (2*cost+64)*(2*(3*q+q*q+q*(q*q))) := by
    have oneSlot := flat_length_le (List.finRange (Count q)) _ _ (one k)
    rw [List.length_finRange] at oneSlot
    exact oneSlot.trans (Nat.mul_le_mul_left _ (V19AdaptiveInstructionLayerDictionary.instructions_length q))
  simpa only [word,List.length_finRange] using flat_length_le (List.finRange m) (slot q) _ perSlot

noncomputable section
local notation "E[" q "," p "]" => ProverResponseLaw.insert (sector q p)
open private OwfCommit.V19AdaptiveInstructionLayer.selectedWithin from V19AdaptiveInstructionLayer

theorem slot_selected (q : ℕ) {m : ℕ} (k : Fin m) (p : Bits (m+m)) :
    run (slot q k) * E[q,p] = E[q,p] * run (selected (entry q) (fun i => eval (conditions q k i) p)) := by
  have h (slots : List (Fin (Count q))) :
      run (slots.flatMap fun i => guarded (conditions q k i) (entry q i)) * E[q,p] =
      E[q,p] * run (slots.flatMap (fun i => if eval (conditions q k i) p then entry q i else [])) := by
    induction slots with
    | nil => simp [run]
    | cons i rest ih =>
      simp only [List.flatMap_cons,run_append]
      rw [Matrix.mul_assoc,V19AdaptiveOpcodeExecution.guarded_initialized,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  exact h _

theorem slot_off (q : ℕ) {m : ℕ} (k : Fin m) (p : Bits (m+m)) (off : p (flag k) = false) :
    run (slot q k) * E[q,p] = E[q,p] := by
  rw [slot_selected]
  have empty : selected (entry q) (fun i => eval (conditions q k i) p) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    simp [condition_value,off]
  rw [empty]
  exact Matrix.mul_one _

theorem slot_on {q m : ℕ} (k : Fin m) (p : Bits (m+m)) (s : Step gates (2^q)) (tail : Message)
    (on : p (flag k) = true)
    (bytes : List.ofFn (p ∘ source k) = V19GateStream.encodeStep (V19GateStream.rawStep s) ++ tail) :
    run (slot q k) * E[q,p] = E[q,p] * step s := by
  rw [slot_selected]
  simp only [condition_value,on,Bool.true_and,V19AdaptiveOpcode.decoded s _ tail bytes,
    V19AdaptiveInstructionLayer.selected_oneHot,entry,V19AdaptiveOpcode.instruction_index,run,Matrix.one_mul]

/-- Stacking the selected instructions also preserves off-diagonal
superpositions across different byte streams. -/
theorem ordered {q m : ℕ} (p : Bits (m+m)) (atSlot : Fin m → Option (Step gates (2^q)))
    (off : ∀ k, atSlot k = none → p (flag k) = false)
    (on : ∀ k s, atSlot k = some s → p (flag k) = true ∧
      ∃ tail, List.ofFn (p ∘ source k) = V19GateStream.encodeStep (V19GateStream.rawStep s) ++ tail) :
    run (word q m) * E[q,p] = E[q,p] * run ((List.finRange m).filterMap atSlot) := by
  have h (slots : List (Fin m)) : run (slots.flatMap (slot q)) * E[q,p] = E[q,p] * run (slots.filterMap atSlot) := by
    induction slots with
    | nil => simp [run]
    | cons k rest ih =>
      simp only [List.flatMap_cons,run_append,Matrix.mul_assoc,List.filterMap_cons]
      cases hs : atSlot k with
      | none => rw [slot_off q k p (off k hs)]; exact ih
      | some s =>
        obtain ⟨bit,tail,starts⟩ := on k s hs
        rw [slot_on k p s tail bit starts,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
        rfl
  exact h _

end
end OwfCommit.V19AdaptiveOpcodeSlots
