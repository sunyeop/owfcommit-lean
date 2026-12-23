import V19ReversibleTransducerIO
import V19ReversibleOWFReadout

/-! A chronological copy of a reversible table's result. Its output has
one presence lane and one data lane in emission order. The input result
bank, including halt and clock wires, is left in place. -/
namespace OwfCommit.V19GateResultStream

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet V19UniformWordMachine
open V19ReversibleTransducerIO V19ReversibleTransducerStep
open V19ReversibleTransducerLogic (Layout Test eval)
open V19OpeningControlledGate (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.V19ReversibleTransducerIO.inputCoord OwfCommit.V19ReversibleTransducerIO.resultBit
  from V19ReversibleTransducerIO
open private OwfCommit.V19ReversibleOWFReadout.readCell_valid OwfCommit.V19ReversibleOWFReadout.read_reversed
  from V19ReversibleOWFReadout

abbrev bankWidth (cap : ℕ) : ℕ := 2*(cap+1)
def emitted (r : Option Result) : Message := (r.map Result.output).getD []
def forwardCode (cap : ℕ) (r : Option Result) : Bits (bankWidth cap) := inputCode (cap+1) (emitted r)

@[simp] theorem forwardCode_slot (cap : ℕ) (r : Option Result) (j : Fin (cap+1)) (data : Bool) :
    forwardCode cap r (inputWire (cap+1) j data) = readCell (emitted r) j.val data :=
  inputCode_wire (cap+1) (emitted r) j data

private def present (cap : ℕ) (i : Fin (cap+1)) : Fin (resultWidth cap) := resultCoord cap (.inr (0,i))
private def datum (cap : ℕ) (i : Fin (cap+1)) : Fin (resultWidth cap) := resultCoord cap (.inr (1,i))

private theorem present_eq (cap : ℕ) (i j : Fin (cap+1)) : present cap i = present cap j ↔ i = j := by
  simp [present]

private theorem present_ne_datum (cap : ℕ) (i j : Fin (cap+1)) : present cap i ≠ datum cap j := by
  intro h
  have tag : (0 : Fin 3) = 1 := congrArg Prod.fst (Sum.inr.inj ((resultCoord cap).injective h))
  exact (by decide : (0 : Fin 3) ≠ 1) tag

private theorem actual_present (cap : ℕ) (i : Fin (cap+1)) (r : Result) :
    resultCode cap (some r) (present cap i) = decide (i.val < r.output.length) := by
  simp [present,resultCode,OwfCommit.V19ReversibleTransducerIO.resultBit,
    OwfCommit.V19ReversibleOWFReadout.readCell_valid]

private theorem actual_datum (cap : ℕ) (i : Fin (cap+1)) (r : Result) :
    resultCode cap (some r) (datum cap i) = readCell r.output.reverse i.val true := by
  simp [datum,resultCode,OwfCommit.V19ReversibleTransducerIO.resultBit]

private def presence (cap : ℕ) (j : Fin (cap+1)) : Test (resultWidth cap) :=
  ⟨[(present cap j,true)],by simp⟩

private def dataAt (cap : ℕ) (len j : Fin (cap+1)) (within : j.val < len.val) : Test (resultWidth cap) :=
  let last : Fin (cap+1) := ⟨len.val-1,by omega⟩
  let d : Fin (cap+1) := ⟨len.val-1-j.val,by omega⟩
  ⟨[(present cap last,true),(present cap len,false),(datum cap d,true)],by
    have distinct : last ≠ len := by
      intro h
      have hval := congrArg Fin.val h
      change len.val-1 = len.val at hval
      omega
    simp [present_eq,distinct,present_ne_datum]⟩

private def candidate (cap : ℕ) (len j : Fin (cap+1)) : List (Test (resultWidth cap)) :=
  if h : j.val < len.val then [dataAt cap len j h] else []

private theorem reversed (r : Result) (len : ℕ) (eq : r.output.length = len) (j : Fin len) :
    readCell r.output.reverse (len-1-j.val) true = readCell r.output j.val true := by
  have within : j.val < r.output.length := by rw [eq]; exact j.isLt
  simpa only [List.reverse_reverse,readCell,List.getElem?_eq_getElem within,ite_true] using
    OwfCommit.V19ReversibleOWFReadout.read_reversed r.output.reverse len j (by simpa only [List.length_reverse] using eq)

private theorem dataAt_eval (cap : ℕ) (len j : Fin (cap+1)) (within : j.val < len.val) (r : Result) :
    (dataAt cap len j within).eval (resultCode cap (some r)) =
      if r.output.length = len.val then readCell r.output j.val true else false := by
  simp only [dataAt,Test.eval,List.all_cons,List.all_nil,Bool.and_true,actual_present,actual_datum]
  by_cases exactLen : r.output.length = len.val
  · have positive : 0 < len.val := by omega
    rw [reversed r len.val exactLen ⟨j.val,within⟩]
    simp [exactLen,positive]
  · by_cases short : r.output.length < len.val
    · have no : ¬len.val-1 < r.output.length := by omega
      simp [exactLen,no]
    · have extra : len.val < r.output.length := by omega
      simp [exactLen,extra]

private theorem candidate_eval (cap : ℕ) (len j : Fin (cap+1)) (r : Result) :
    eval (candidate cap len j) (resultCode cap (some r)) =
      if r.output.length = len.val then readCell r.output j.val true else false := by
  unfold candidate
  split
  · rename_i within
    simp [eval,dataAt_eval cap len j within r]
  · rename_i outside
    by_cases same : r.output.length = len.val
    · have absent : r.output.length ≤ j.val := by omega
      simp [same,eval,readCell,List.getElem?_eq_none_iff.mpr absent]
    · simp [same,eval]

private theorem candidate_timeout (cap : ℕ) (len j : Fin (cap+1)) :
    eval (candidate cap len j) (resultCode cap none) = false := by
  unfold candidate
  split <;> simp [eval,Test.eval,dataAt]

private theorem eval_append {m : ℕ} (l r : List (Test m)) (x : Bits m) :
    eval (l++r) x = xor (eval l x) (eval r x) := by
  induction l with
  | nil => simp [eval]
  | cons _ _ ih => simp [eval,ih]

private theorem eval_single {A : Type} [DecidableEq A] {m : ℕ}
    (xs : List A) (nodup : xs.Nodup) (F : A → List (Test m)) (a : A) (x : Bits m)
    (off : ∀ i, i ≠ a → eval (F i) x = false) :
    eval (xs.flatMap F) x = if a ∈ xs then eval (F a) x else false := by
  induction xs with
  | nil => simp [eval]
  | cons i rest ih =>
    rw [List.flatMap_cons,eval_append,ih (List.nodup_cons.mp nodup).2]
    by_cases same : i = a
    · subst i
      simp [(List.nodup_cons.mp nodup).1]
    · simp [off i same,Ne.symm same]

/-- Presence is copied directly. Each data bit is selected by the unique
pair of presence flags delimiting the full result length. -/
def formula (cap : ℕ) (a : Fin (bankWidth cap)) : List (Test (resultWidth cap)) :=
  match (OwfCommit.V19ReversibleTransducerIO.inputCoord (cap+1)).symm a with
  | .inl j => [presence cap j]
  | .inr j => (List.finRange (cap+1)).flatMap fun len => candidate cap len j

theorem formula_eval (cap : ℕ) (r : Option Result) (fits : (emitted r).length ≤ cap)
    (a : Fin (bankWidth cap)) :
    eval (formula cap a) (resultCode cap r) = forwardCode cap r a := by
  obtain ⟨j | j,rfl⟩ := (OwfCommit.V19ReversibleTransducerIO.inputCoord (cap+1)).surjective a
  · change eval (formula cap (inputWire (cap+1) j false)) (resultCode cap r) =
      forwardCode cap r (inputWire (cap+1) j false)
    rw [forwardCode,inputCode_wire]
    cases r <;> simp [formula,inputWire,eval,Test.eval,presence,emitted,actual_present,
      OwfCommit.V19ReversibleOWFReadout.readCell_valid]
  · change eval (formula cap (inputWire (cap+1) j true)) (resultCode cap r) =
      forwardCode cap r (inputWire (cap+1) j true)
    rw [forwardCode,inputCode_wire]
    simp only [formula,inputWire,ite_true,Equiv.symm_apply_apply]
    cases r with
    | none =>
      have empty (xs : List (Fin (cap+1))) :
          eval (xs.flatMap (fun len => candidate cap len j)) (resultCode cap none) = false := by
        induction xs with
        | nil => rfl
        | cons a xs ih => rw [List.flatMap_cons,eval_append,candidate_timeout,ih]; rfl
      exact empty _
    | some r =>
      let a : Fin (cap+1) := ⟨r.output.length,Nat.lt_succ_of_le fits⟩
      have off (i : Fin (cap+1)) (different : i ≠ a) :
          eval (candidate cap i j) (resultCode cap (some r)) = false := by
        rw [candidate_eval,ite_eq_right]
        exact fun h => different (Fin.ext h.symm)
      rw [eval_single _ (List.nodup_finRange _) _ a _ off,ite_eq_left (List.mem_finRange a),candidate_eval]
      exact ite_eq_left rfl

theorem formula_count (cap : ℕ) (a : Fin (bankWidth cap)) : (formula cap a).length ≤ cap+1 := by
  unfold formula
  generalize (OwfCommit.V19ReversibleTransducerIO.inputCoord (cap+1)).symm a = slot
  rcases slot with j | j
  · simp
  · have h (xs : List (Fin (cap+1))) : (xs.flatMap (fun len => candidate cap len j)).length ≤ xs.length := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        have each : (candidate cap i j).length ≤ 1 := by unfold candidate; split <;> simp
        simp only [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    exact (h _).trans_eq List.length_finRange

theorem formula_arity (cap : ℕ) (a : Fin (bankWidth cap)) (t : Test (resultWidth cap))
    (h : t ∈ formula cap a) : t.literals.length ≤ 3 := by
  unfold formula at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    change 1 ≤ 3
    decide
  · obtain ⟨len,_,seen⟩ := List.mem_flatMap.mp h
    unfold candidate at seen
    split at seen
    · obtain rfl := List.mem_singleton.mp seen
      exact le_rfl
    · simp at seen

def word {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap)) : Word q :=
  V19ReversibleTransducerLogic.word L (formula cap)

def inverse {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap)) : Word q :=
  (word cap L).reverse.map fun step => (step.1,!step.2)

theorem word_length {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap)) :
    (word cap L).length ≤ 70*(2*(cap+1)*(cap+1)) := by
  refine (V19ReversibleTransducerLogic.word_length_le_70 L (formula cap) (formula_arity cap)).trans ?_
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _ : Fin (bankWidth cap), (cap+1) := Finset.sum_le_sum fun a _ => formula_count cap a
    _ = _ := by simp

noncomputable section

def copy {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap))
    (r : Option Result) (x : Bits q) : Bits q := by
  classical
  exact fun i => if h : ∃ j, L.output j = i then xor (x i) (forwardCode cap r h.choose) else x i

theorem copy_out {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap))
    (r : Option Result) (x : Bits q) (j : Fin (bankWidth cap)) :
    copy cap L r x (L.output j) = xor (x (L.output j)) (forwardCode cap r j) := by
  have hit : ∃ i, L.output i = L.output j := ⟨j,rfl⟩
  rw [copy,dite_eq_left hit,L.output.injective hit.choose_spec]

theorem copy_other {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap))
    (r : Option Result) (x : Bits q) (i : Fin q) (apart : ∀ j, i ≠ L.output j) :
    copy cap L r x i = x i := by
  rw [copy,dite_eq_right (fun h => apart h.choose h.choose_spec.symm)]

private theorem actual_copy {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap))
    (r : Option Result) (fits : (emitted r).length ≤ cap) (x : Bits q)
    (loaded : V19ReversibleTransducerLogic.read L x = resultCode cap r) :
    V19ReversibleTransducerLogic.apply L (formula cap) x = copy cap L r x := by
  funext i
  by_cases hit : ∃ j, L.output j = i
  · obtain ⟨j,rfl⟩ := hit
    rw [V19ReversibleTransducerLogic.apply_output,loaded,formula_eval cap r fits,copy_out]
  · have apart j : i ≠ L.output j := fun h => hit ⟨j,h.symm⟩
    rw [V19ReversibleTransducerLogic.apply_other _ _ _ _ apart,copy_other cap L r x i apart]

theorem word_entry {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap))
    (r : Option Result) (fits : (emitted r).length ≤ cap) (a x : Bits q)
    (loaded : V19ReversibleTransducerLogic.read L x = resultCode cap r) :
    run (word cap L) (basis q a) (basis q x) = if a = copy cap L r x then 1 else 0 := by
  rw [word,V19ReversibleTransducerLogic.entry,actual_copy cap L r fits x loaded]

/-- The same word in reverse is the exact inverse on all initialized
columns, preserving the original machine result. -/
theorem restored_entry {q : ℕ} (cap : ℕ) (L : Layout q (resultWidth cap) (bankWidth cap)) (a x : Bits q) :
    run (word cap L ++ inverse cap L) (basis q a) (basis q x) = if a = x then 1 else 0 := by
  have gram : (run (word cap L))ᴴ * run (word cap L) = 1 :=
    Unitary.coe_star_mul_self (V19MeasuredGateError.wordUnitary (word cap L))
  rw [show inverse cap L = backward (word cap L) from rfl,run_append,run_backward,gram]
  simp [Matrix.one_apply,(basis q).injective.eq_iff]

end
end OwfCommit.V19GateResultStream
