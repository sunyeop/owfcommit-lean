import V19AdaptiveGatePayload
import V19ReversibleTransducerLogic

/-! Reversible removal of the unary gate-stream width declaration. Exactly
one possible header contributes to a payload bit. The original byte tape,
any other live data, and the borrowed work wire are preserved. -/
namespace OwfCommit.V19GatePayloadHeader

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19ReversibleTransducerLogic (Layout Test eval read)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private def earlier {m : ℕ} (k : Fin m) : List (Fin m) :=
  (List.finRange k.val).map (Fin.castLE (Nat.le_of_lt k.isLt))

private theorem earlier_mem {m : ℕ} (i k : Fin m) : i ∈ earlier k ↔ i.val < k.val := by
  constructor
  · intro mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact j.isLt
  · intro h
    exact List.mem_map.mpr ⟨⟨i.val,h⟩,List.mem_finRange _,Fin.ext rfl⟩

@[simp] private theorem earlier_length {m : ℕ} (k : Fin m) : (earlier k).length = k.val := by
  simp [earlier]

private theorem earlier_nodup {m : ℕ} (k : Fin m) : (earlier k).Nodup :=
  (List.nodup_finRange k.val).map (Fin.castLE_injective _)

private def source {m : ℕ} (k j : Fin m) (fit : k.val+1+j.val < m) : Fin m := ⟨k.val+1+j.val,fit⟩

private def test {m : ℕ} (k j : Fin m) (fit : k.val+1+j.val < m) : Test m where
  literals := (source k j fit,true)::(k,false)::(earlier k).map (·,true)
  nodup := by
    simp only [List.map_cons,List.map_map,Function.comp_def,List.map_id']
    refine .cons ?_ (.cons ?_ (earlier_nodup k))
    · intro mem
      rcases List.mem_cons.mp mem with same | old
      · have e := congrArg Fin.val same
        change k.val+1+j.val = k.val at e
        omega
      · have lt := (earlier_mem _ _).mp old
        change k.val+1+j.val < k.val at lt
        omega
    · intro mem
      exact (Nat.lt_irrefl _) ((earlier_mem k k).mp mem)

private theorem test_true {m : ℕ} (p : Bits m) (k j : Fin m) (fit : k.val+1+j.val < m) :
    (test k j fit).eval p = true ↔ p (source k j fit) = true ∧ p k = false ∧
      ∀ i : Fin m, i.val < k.val → p i = true := by
  simp only [Test.eval,test,List.all_cons,Bool.and_eq_true,beq_iff_eq,List.all_map,List.all_eq_true,
    Function.comp_def,earlier_mem]

private def row {m : ℕ} (j k : Fin m) : List (Test m) :=
  if fit : k.val+1+j.val < m then [test k j fit] else []

def tests {m : ℕ} (j : Fin m) : List (Test m) := (List.finRange m).flatMap (row j)

private theorem append_eval {m : ℕ} (a b : List (Test m)) (p : Bits m) : eval (a++b) p = xor (eval a p) (eval b p) := by
  induction a with
  | nil => simp [eval]
  | cons h a ih => simp only [eval,List.cons_append,ih,Bool.xor_assoc]

def payloadBitsAt {m : ℕ} (p : Bits m) (k j : Fin m) : Bool :=
  if fit : k.val+1+j.val < m then p (source k j fit) else false

private theorem eval_row {m : ℕ} (p : Bits m) (q j k : Fin m)
    (mark : p q = false) (before : ∀ i : Fin m, i.val < q.val → p i = true) :
    eval (row j k) p = if k = q then payloadBitsAt p q j else false := by
  unfold row
  by_cases fit : k.val+1+j.val < m
  · rw [dite_eq_left fit]
    simp only [eval,Bool.xor_false]
    apply Bool.eq_iff_iff.mpr
    rw [test_true]
    by_cases same : k = q
    · subst k
      simp only [payloadBitsAt,dite_eq_left fit,mark,true_and]
      exact ⟨And.left,fun h => ⟨h,before⟩⟩
    · rw [ite_eq_right same]
      constructor
      · intro h
        have ne : k.val ≠ q.val := fun e => same (Fin.ext e)
        rcases lt_or_gt_of_ne ne with lt | gt
        · exact h.2.1.symm.trans (before k lt)
        · exact mark.symm.trans (h.2.2 q gt)
      · intro impossible
        cases impossible
  · rw [dite_eq_right fit]
    by_cases same : k = q
    · subst k
      simp [eval,payloadBitsAt,fit]
    · simp [eval,same]

/-- The active header index selects a known suffix, padding the right end
with false. The result is independent of all bits after the copied suffix. -/
theorem eval_at {m : ℕ} (p : Bits m) (q j : Fin m)
    (mark : p q = false) (before : ∀ i : Fin m, i.val < q.val → p i = true) :
    eval (tests j) p = payloadBitsAt p q j := by
  have filtered (ks : List (Fin m)) (distinct : ks.Nodup) :
      eval (ks.flatMap (row j)) p = if q ∈ ks then payloadBitsAt p q j else false := by
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.flatMap_cons,append_eval,eval_row p q j k mark before,ih (List.nodup_cons.mp distinct).2]
      by_cases same : k = q
      · subst k
        simp [(List.nodup_cons.mp distinct).1]
      · simp [same,Ne.symm same]
  simpa only [tests,List.mem_finRange,ite_true] using filtered (List.finRange m) (List.nodup_finRange m)

theorem eval_all_true {m : ℕ} (p : Bits m) (all : ∀ i, p i = true) (j : Fin m) : eval (tests j) p = false := by
  have one (k : Fin m) : eval (row j k) p = false := by
    unfold row
    split
    · simp only [eval,Bool.xor_false]
      apply Bool.eq_false_iff.mpr
      simp [test_true,all]
    · rfl
  unfold tests
  induction List.finRange m with
  | nil => rfl
  | cons k ks ih => simp only [List.flatMap_cons,append_eval,one,ih,Bool.false_xor]

open V19AdaptiveGatePayload (bytes payload)

theorem eval_padded {q m : ℕ} (tail : Message) (fits : (V19GateStream.unary q ++ tail).length ≤ m)
    (j : Fin m) : eval (tests j) (bytes m (V19GateStream.unary q ++ tail)) = bytes m tail j := by
  have width : q < m := by simp [V19GateStream.unary] at fits; omega
  let k : Fin m := ⟨q,width⟩
  have mark : bytes m (V19GateStream.unary q ++ tail) k = false := by
    unfold bytes V19GateStream.unary
    rw [List.append_assoc,List.getElem?_append_right (by simp [k]),List.length_replicate]
    simp [k]
  have earlier : ∀ i : Fin m, i.val < k.val → bytes m (V19GateStream.unary q ++ tail) i = true := by
    intro i low
    change i.val < q at low
    unfold bytes V19GateStream.unary
    rw [List.append_assoc,List.getElem?_append_left (by simpa using low),List.getElem?_replicate_of_lt low]
    rfl
  rw [eval_at _ k j mark earlier]
  by_cases taken : q+1+j.val < m
  · simp only [payloadBitsAt,k,dite_eq_left taken,source,bytes]
    have len : (V19GateStream.unary q).length = q+1 := by simp [V19GateStream.unary]
    rw [List.getElem?_append_right (by omega : (V19GateStream.unary q).length ≤ q+1+j.val),len,
      Nat.add_sub_cancel_left]
  · have atEnd : tail.length ≤ j.val := by simp [V19GateStream.unary] at fits; omega
    simp only [payloadBitsAt,k,dite_eq_right taken,bytes,List.getElem?_eq_none atEnd]
    rfl

/-- A successfully parsed gate block has exactly this header. The rest of
the saved tape includes all three serialized lists and any right padding. -/
theorem eval_accepted {m : ℕ} {input : Message} {b : V19GateStream.Block}
    (ok : V19GateStream.decode input = some b) (fits : input.length ≤ m) (j : Fin m) :
    eval (tests j) (bytes m input) = bytes m (payload b.qubits input) j := by
  let suffix := V19GateStream.encodeWord (b.forward.map V19GateStream.rawStep) ++
    V19GateStream.encodeWord (b.matchPhase.map V19GateStream.rawStep) ++
    V19GateStream.encodeWord (b.zeroPhase.map V19GateStream.rawStep)
  have encoded : input = V19GateStream.unary b.qubits ++ suffix := by
    rw [V19CanonicalGateStream.encode_of_decode ok]
    simp [V19GateStream.encode,V19GateStream.encodeRaw,V19GateStream.Block.raw,suffix,List.append_assoc]
  rw [encoded,eval_padded suffix (encoded ▸ fits)]
  simp [payload]

def word {w m : ℕ} (L : Layout w m m) := V19ReversibleTransducerLogic.word L tests

theorem word_length {w m : ℕ} (L : Layout w m m) :
    (word L).length ≤ (2*(m+2)+(m+3)^3)*(m*m) := by
  have arity (j : Fin m) (t : Test m) (included : t ∈ tests j) : t.literals.length ≤ m+2 := by
    obtain ⟨k,_,found⟩ := List.mem_flatMap.mp included
    unfold row at found
    split at found
    · simp only [List.mem_singleton] at found
      subst t
      simp only [test,List.length_cons,List.length_map,earlier_length]
      have := k.isLt
      omega
    · cases found
  have count (j : Fin m) : (tests j).length ≤ m := by
    have one (k : Fin m) : (row j k).length ≤ 1 := by unfold row; split <;> simp
    have many (ks : List (Fin m)) : (ks.flatMap (row j)).length ≤ ks.length := by
      induction ks with
      | nil => rfl
      | cons k rest ih =>
        simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_comm 1] using Nat.add_le_add (one k) ih
    simpa only [tests,List.length_finRange] using many (List.finRange m)
  have total : ∑ j : Fin m, (tests j).length ≤ m*m := by
    calc
      _ ≤ ∑ _j : Fin m, m := Finset.sum_le_sum (fun j _ => count j)
      _ = _ := by simp
  exact (V19ReversibleTransducerLogic.word_length L tests (m+2) arity).trans (Nat.mul_le_mul_left _ total)

theorem output_xor {w m : ℕ} (L : Layout w m m) (x : Bits w) (q j : Fin m)
    (mark : read L x q = false) (before : ∀ i : Fin m, i.val < q.val → read L x i = true) :
    V19ReversibleTransducerLogic.apply L tests x (L.output j) =
      xor (x (L.output j)) (payloadBitsAt (read L x) q j) := by
  rw [V19ReversibleTransducerLogic.apply_output,eval_at _ _ _ mark before]

theorem output_accepted {w m : ℕ} (L : Layout w m m) (x : Bits w) (j : Fin m)
    {input : Message} {b : V19GateStream.Block} (ok : V19GateStream.decode input = some b)
    (fits : input.length ≤ m) (saved : read L x = bytes m input) :
    V19ReversibleTransducerLogic.apply L tests x (L.output j) =
      xor (x (L.output j)) (bytes m (payload b.qubits input) j) := by
  rw [V19ReversibleTransducerLogic.apply_output,saved,eval_accepted ok fits]

theorem preserves_other {w m : ℕ} (L : Layout w m m) (x : Bits w) (i : Fin w)
    (outside : ∀ j, i ≠ L.output j) : V19ReversibleTransducerLogic.apply L tests x i = x i :=
  V19ReversibleTransducerLogic.apply_other L tests x i outside

noncomputable section
open scoped Classical

theorem entry {w m : ℕ} (L : Layout w m m) (a x : Bits w) :
    run (word L) (basis w a) (basis w x) =
      if a = V19ReversibleTransducerLogic.apply L tests x then 1 else 0 :=
  V19ReversibleTransducerLogic.entry L tests a x

/-- Give the desired output bits and identity on all other wires to use the
same exact physical column law on accepted input bytes. -/
theorem accepted_entry {w m : ℕ} (L : Layout w m m) (a x y : Bits w)
    {input : Message} {b : V19GateStream.Block} (ok : V19GateStream.decode input = some b)
    (fits : input.length ≤ m) (saved : read L x = bytes m input)
    (copied : ∀ j, y (L.output j) = xor (x (L.output j)) (bytes m (payload b.qubits input) j))
    (same : ∀ i, (∀ j, i ≠ L.output j) → y i = x i) :
    run (word L) (basis w a) (basis w x) = if a = y then 1 else 0 := by
  rw [entry]
  have action : V19ReversibleTransducerLogic.apply L tests x = y := by
    funext i
    by_cases inTarget : ∃ j, i = L.output j
    · obtain ⟨j,rfl⟩ := inTarget
      rw [output_accepted L x j ok fits saved,copied j]
    · have outside : ∀ j, i ≠ L.output j := fun j e => inTarget ⟨j,e⟩
      exact (preserves_other L x i outside).trans (same i outside).symm
  rw [action]

end
end OwfCommit.V19GatePayloadHeader
