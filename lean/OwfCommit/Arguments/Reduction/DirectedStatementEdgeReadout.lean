import OwfCommit.Arguments.Reduction.DirectedGraphEvaluatorWord
import OwfCommit.OneWayness.ReversibleOWFReadout

/-! Read the graph directly from the reversible statement machine's
reverse result bank. Each candidate length uses a fixed read-only
address permutation. No forward copy of the graph word is allocated. -/
namespace OwfCommit.DirectedStatementEdgeReadout

open UniformWordMachine ReversibleTransducerIO ReversibleTransducerStep
open DirectedGraphEvaluator ReversibleTransducerLogic

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open private OwfCommit.ReversibleTransducerIO.inputCoord OwfCommit.ReversibleTransducerIO.resultBit
  from OwfCommit.Machines.ReversibleTransducerIO
open private OwfCommit.ReversibleOWFReadout.readCell_valid OwfCommit.ReversibleOWFReadout.read_reversed
  from OwfCommit.OneWayness.ReversibleOWFReadout
open private OwfCommit.DirectedGraphEvaluatorWord.candidate OwfCommit.DirectedGraphEvaluatorWord.candidate_eval
  OwfCommit.DirectedGraphEvaluatorWord.shapeTest OwfCommit.DirectedGraphEvaluatorWord.exactTest_spec
  OwfCommit.DirectedGraphEvaluatorWord.required_present OwfCommit.DirectedGraphEvaluatorWord.formula_count
  OwfCommit.DirectedGraphEvaluatorWord.formula_arity
  OwfCommit.DirectedGraphEvaluatorWord.valid OwfCommit.DirectedGraphEvaluatorWord.eval_append
  from OwfCommit.Arguments.Reduction.DirectedGraphEvaluatorWord

local notation "cand" => OwfCommit.DirectedGraphEvaluatorWord.candidate

private def revIndex {m : ℕ} (len : ℕ) (i : Fin m) : Fin m :=
  if good : i.val < len ∧ len ≤ m then ⟨len-1-i.val,by omega⟩ else i

private theorem revIndex_twice {m : ℕ} (len : ℕ) (i : Fin m) :
    revIndex len (revIndex len i) = i := by
  unfold revIndex
  by_cases good : i.val < len ∧ len ≤ m
  · rw [dite_eq_left good,dite_eq_left (show len-1-i.val < len ∧ len ≤ m by omega)]
    apply Fin.ext
    change len-1-(len-1-i.val) = _
    omega
  · rw [dite_eq_right good,dite_eq_right good]

private def resultInput (cap len : ℕ) : Fin (2*(cap+1)) ↪ Fin (resultWidth cap) where
  toFun j := resultCoord cap <| .inr <| match (OwfCommit.ReversibleTransducerIO.inputCoord (cap+1)).symm j with
    | .inl i => (0,i)
    | .inr i => (1,revIndex len i)
  inj' := by
    intro a b h
    have pair := Sum.inr.inj ((resultCoord cap).injective h)
    apply (OwfCommit.ReversibleTransducerIO.inputCoord (cap+1)).symm.injective
    cases ha : (OwfCommit.ReversibleTransducerIO.inputCoord (cap+1)).symm a <;>
      cases hb : (OwfCommit.ReversibleTransducerIO.inputCoord (cap+1)).symm b <;> rw [ha,hb] at pair
    · exact congrArg Sum.inl (congrArg Prod.snd pair)
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst pair))
    · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.fst pair))
    · exact congrArg Sum.inr ((revIndex_twice len _).symm.trans
        ((congrArg (revIndex len) (congrArg Prod.snd pair)).trans (revIndex_twice len _)))

private theorem resultInput_presence (cap len : ℕ) (i : Fin (cap+1)) :
    resultInput cap len (inputWire (cap+1) i false) = resultCoord cap (.inr (0,i)) := by
  simp [resultInput,inputWire]

private theorem resultInput_data (cap len : ℕ) (i : Fin (cap+1)) :
    resultInput cap len (inputWire (cap+1) i true) = resultCoord cap (.inr (1,revIndex len i)) := by
  simp [resultInput,inputWire]

private theorem read_presence (cap len : ℕ) (r : Result) (i : Fin (cap+1)) :
    resultCode cap (some r) (resultInput cap len (inputWire (cap+1) i false)) =
      decide (i.val < r.output.length) := by
  simp [resultInput_presence,resultCode,OwfCommit.ReversibleTransducerIO.resultBit,
    OwfCommit.ReversibleOWFReadout.readCell_valid]

private theorem read_data (cap len : ℕ) (r : Result) (i : Fin (cap+1)) :
    resultCode cap (some r) (resultInput cap len (inputWire (cap+1) i true)) =
      readCell r.output.reverse (revIndex len i).val true := by
  simp [resultInput_data,resultCode,OwfCommit.ReversibleTransducerIO.resultBit]

private theorem input_at_length (cap len : ℕ) (r : Result) (known : r.output.length = len)
    (fit : len ≤ cap+1) :
    resultCode cap (some r) ∘ resultInput cap len = inputCode (cap+1) r.output := by
  funext j
  obtain ⟨i | i,rfl⟩ := (OwfCommit.ReversibleTransducerIO.inputCoord (cap+1)).surjective j
  · change resultCode cap (some r) (resultInput cap len (inputWire (cap+1) i false)) =
      inputCode (cap+1) r.output (inputWire (cap+1) i false)
    simp [read_presence,OwfCommit.ReversibleOWFReadout.readCell_valid]
  · change resultCode cap (some r) (resultInput cap len (inputWire (cap+1) i true)) =
      inputCode (cap+1) r.output (inputWire (cap+1) i true)
    rw [read_data,inputCode_wire]
    by_cases hi : i.val < len
    · rw [revIndex,dite_eq_left ⟨hi,fit⟩]
      have h : i.val < r.output.length := by omega
      simpa only [List.reverse_reverse,readCell,List.getElem?_eq_getElem h,ite_true] using
        (OwfCommit.ReversibleOWFReadout.read_reversed r.output.reverse len ⟨i,hi⟩
          (by simpa only [List.length_reverse] using known))
    · rw [revIndex,dite_eq_right (fun h => hi h.1)]
      simp [readCell,known,hi]

private def readdress {m d : ℕ} (f : Fin m ↪ Fin d) (t : Test m) : Test d where
  literals := t.literals.map fun a => (f a.1,a.2)
  nodup := by
    rw [List.map_map]
    change (t.literals.map (f ∘ Prod.fst)).Nodup
    rw [← List.map_map]
    exact t.nodup.map f.injective

private theorem readdress_one {m d : ℕ} (f : Fin m ↪ Fin d) (t : Test m) (x : Bits d) :
    (readdress f t).eval x = t.eval (x ∘ f) := by
  simp [Test.eval,readdress,List.all_map,Function.comp_def]

private theorem readdress_eval {m d : ℕ} (f : Fin m ↪ Fin d) (ts : List (Test m)) (x : Bits d) :
    eval (ts.map (readdress f)) x = eval ts (x ∘ f) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [eval,readdress_one,ih]

private def candidate (cap k u v : ℕ) : List (Test (resultWidth cap)) :=
  (cand (cap+1) k u v).map (readdress (resultInput cap (inputLength k)))

private theorem test_ne_length (cap k : ℕ) (arc : Option ℕ) (r : Result)
    (fit : inputLength k < cap+1) (wrong : r.output.length ≠ inputLength k) :
    (OwfCommit.DirectedGraphEvaluatorWord.shapeTest (cap+1) k arc).eval
      (resultCode cap (some r) ∘ resultInput cap (inputLength k)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have nonzero : 0 < inputLength k := by simp [inputLength]
  have pred : inputLength k - 1 + 1 = inputLength k := by omega
  have allows := (OwfCommit.DirectedGraphEvaluatorWord.exactTest_spec _ _).mp yes
  have last := allows (inputWire (cap+1) ⟨inputLength k-1,by omega⟩ false) true
    (by simp [OwfCommit.DirectedGraphEvaluatorWord.required_present,pred])
  have stop := allows (inputWire (cap+1) ⟨inputLength k,fit⟩ false) false
    (by simp [OwfCommit.DirectedGraphEvaluatorWord.required_present])
  simp only [Function.comp_apply,read_presence] at last stop
  have good := of_decide_eq_true last
  have endExact := of_decide_eq_false stop
  exact wrong (by omega)

private theorem candidate_eval (cap k u v : ℕ) (r : Result) (fits : r.output.length < cap+1) :
    eval (candidate cap k u v) (resultCode cap (some r)) =
      eval (cand (cap+1) k u v) (inputCode (cap+1) r.output) := by
  rw [candidate,readdress_eval]
  by_cases h : r.output.length = inputLength k
  · rw [input_at_length cap _ r h (by omega)]
  · rw [OwfCommit.DirectedGraphEvaluatorWord.candidate_eval]
    have no : ¬(∃ table, GraphWire.readUnary r.output = some (k,table) ∧ table.length = (k+1)*(k+1)) :=
      fun yes => h (((wellFormed_iff r.output k).mp yes).1)
    have notValid : ¬ (inputLength k < cap+1 ∧ OwfCommit.DirectedGraphEvaluatorWord.valid r.output k) :=
      fun yes => no yes.2
    rw [ite_eq_right notValid]
    unfold OwfCommit.DirectedGraphEvaluatorWord.candidate
    split
    · rename_i fit
      cases lookup k u v with
      | none => rfl
      | some arc => simp [eval,test_ne_length cap k arc r fit h]
    · rfl

/-- The graph query uses only the statement result wires as controls. -/
def formula (cap u v : ℕ) : List (Test (resultWidth cap)) :=
  (if base u v then [⟨[],by simp⟩] else []) ++
    (List.range (cap+1)).flatMap (fun k => candidate cap k u v)

theorem formula_eval (cap u v : ℕ) (r : Result) (fit : r.output.length < cap+1) :
    eval (formula cap u v) (resultCode cap (some r)) = targetBit r.output u v := by
  rw [← answer_eq,← DirectedGraphEvaluatorWord.formula_eval (cap+1) u v r.output fit]
  have parts (ks : List ℕ) :
      eval (ks.flatMap (fun k => candidate cap k u v)) (resultCode cap (some r)) =
        eval (ks.flatMap (fun k => cand (cap+1) k u v)) (inputCode (cap+1) r.output) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.flatMap_cons,OwfCommit.DirectedGraphEvaluatorWord.eval_append,ih,candidate_eval cap k u v r fit]
  simp only [formula,DirectedGraphEvaluatorWord.formula,
    OwfCommit.DirectedGraphEvaluatorWord.eval_append,parts]
  cases base u v <;> rfl

theorem formula_count (cap u v : ℕ) : (formula cap u v).length ≤ cap+2 := by
  have same (ks : List ℕ) : (ks.flatMap (fun k => candidate cap k u v)).length =
      (ks.flatMap (fun k => cand (cap+1) k u v)).length := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.flatMap_cons,List.length_append,ih]
      rw [candidate,List.length_map]
  have original := OwfCommit.DirectedGraphEvaluatorWord.formula_count (cap+1) u v
  unfold formula DirectedGraphEvaluatorWord.formula at *
  simp only [List.length_append,same] at *
  cases h : base u v <;> simpa only [h,Bool.false_eq_true,ite_true,ite_false,List.length_nil,
    List.length_singleton] using original

theorem formula_arity (cap u v : ℕ) (t : Test (resultWidth cap)) (mem : t ∈ formula cap u v) :
    t.literals.length ≤ 2*(cap+1) := by
  rcases List.mem_append.mp mem with first | rest
  · cases h : base u v <;> simp [h] at first
    subst t
    exact Nat.zero_le _
  · obtain ⟨i,hi,source⟩ := List.mem_flatMap.mp rest
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp source
    have hform : s ∈ DirectedGraphEvaluatorWord.formula (cap+1) u v :=
      List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,hi,hs⟩))
    simpa only [readdress,List.length_map] using
      OwfCommit.DirectedGraphEvaluatorWord.formula_arity (cap+1) u v s hform

end OwfCommit.DirectedStatementEdgeReadout
