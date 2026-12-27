import OwfCommit.Extraction.CHV.PivotController
import OwfCommit.OneWayness.ReversibleOWFReadout

/-! Read a blank prompt directly from the reversible observer's reverse
output bank. The circuit ranges over output lengths, not histories. -/
namespace OwfCommit.CHVPivotControllerRoute

open ClassicalInteraction UniformWordMachine CHVPivotController
open ReversibleTransducerIO ReversibleTransducerStep
open ReversibleTransducerLogic SimulatorCost FiniteGateSet
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private OwfCommit.ReversibleTransducerIO.resultBit from OwfCommit.Machines.ReversibleTransducerIO
open private OwfCommit.ReversibleTransducerIO.inputCoord from OwfCommit.Machines.ReversibleTransducerIO
open private OwfCommit.ReversibleOWFReadout.readCell_valid OwfCommit.ReversibleOWFReadout.read_reversed
  from OwfCommit.OneWayness.ReversibleOWFReadout

private def status (cap : ℕ) : Fin (resultWidth cap) := resultCoord cap (.inl 0)
private def valid (cap : ℕ) (j : Fin (cap+1)) : Fin (resultWidth cap) := resultCoord cap (.inr (0,j))
private def datum (cap : ℕ) (j : Fin (cap+1)) : Fin (resultWidth cap) := resultCoord cap (.inr (1,j))

private theorem status_ne_valid (cap : ℕ) (j : Fin (cap+1)) : status cap ≠ valid cap j := by
  intro h
  cases (resultCoord cap).injective h

private theorem status_ne_datum (cap : ℕ) (j : Fin (cap+1)) : status cap ≠ datum cap j := by
  intro h
  cases (resultCoord cap).injective h

private theorem valid_ne_datum (cap : ℕ) (j k : Fin (cap+1)) : valid cap j ≠ datum cap k := by
  intro h
  have impossible : (0 : Fin 3) = 1 :=
    congrArg Prod.fst (Sum.inr.inj ((resultCoord cap).injective h))
  exact (by decide : (0 : Fin 3) ≠ 1) impossible

private theorem valid_eq (cap : ℕ) (j k : Fin (cap+1)) : valid cap j = valid cap k ↔ j = k := by
  simp [valid]

private theorem datum_eq (cap : ℕ) (j k : Fin (cap+1)) : datum cap j = datum cap k ↔ j = k := by
  simp [datum]

/-- Select a constant zero, constant one, or a bit of the observer's
emitted control suffix. A data bit can only name an index after the header. -/
inductive Read (len : ℕ)
  | zero
  | one
  | suffix (i : Fin (len-2))

private def prefixTest (cap : ℕ) (len : Fin (cap+1)) (enough : 2 ≤ len.val) :
    Test (resultWidth cap) :=
  let prev : Fin (cap+1) := ⟨len.val-1,by omega⟩
  let prev₂ : Fin (cap+1) := ⟨len.val-2,by omega⟩
  ⟨[(status cap,true),(valid cap prev,true),(valid cap len,false),
      (datum cap prev,true),(datum cap prev₂,false)],by
    have diff : prev ≠ len := fun h => by
      have eq := congrArg Fin.val h
      change len.val-1 = len.val at eq
      omega
    have earlier : prev ≠ prev₂ := fun h => by
      have eq := congrArg Fin.val h
      change len.val-1 = len.val-2 at eq
      omega
    simp [status_ne_valid,status_ne_datum,valid_ne_datum,valid_eq,datum_eq,diff,earlier]⟩

private def suffixTest (cap : ℕ) (len : Fin (cap+1)) (enough : 2 ≤ len.val) (i : Fin (len.val-2)) :
    Test (resultWidth cap) :=
  let prev : Fin (cap+1) := ⟨len.val-1,by omega⟩
  let prev₂ : Fin (cap+1) := ⟨len.val-2,by omega⟩
  let v : Fin (cap+1) := ⟨len.val-3-i.val,by omega⟩
  ⟨(prefixTest cap len enough).literals ++ [(datum cap v,true)],by
    have earlier₁ : prev ≠ v := fun h => by
      have eq := congrArg Fin.val h
      change len.val-1 = len.val-3-i.val at eq
      have fits := i.isLt
      omega
    have earlier₂ : prev₂ ≠ v := fun h => by
      have eq := congrArg Fin.val h
      change len.val-2 = len.val-3-i.val at eq
      have fits := i.isLt
      omega
    rw [List.map_append,List.nodup_append]
    refine ⟨(prefixTest cap len enough).nodup,by simp,?_⟩
    simp [prefixTest,prev,prev₂,v,status_ne_datum,valid_ne_datum,datum_eq,earlier₁,earlier₂]⟩

private def term (cap : ℕ) (len : Fin (cap+1)) (pick : Read len.val) : List (Test (resultWidth cap)) :=
  if enough : 2 ≤ len.val then
    match pick with
    | .zero => []
    | .one => [prefixTest cap len enough]
    | .suffix i => [suffixTest cap len enough i]
  else []

/-- Compile one output wire with a term for each possible emitted length.
Each candidate only compares the halt, length and blank prompt bits. -/
def clauses (cap : ℕ) (pick : (len : Fin (cap+1)) → Read len.val) : List (Test (resultWidth cap)) :=
  (List.finRange (cap+1)).flatMap fun len => term cap len (pick len)

theorem clauses_count (cap : ℕ) (pick : (len : Fin (cap+1)) → Read len.val) :
    (clauses cap pick).length ≤ cap+1 := by
  have count (len : Fin (cap+1)) : (term cap len (pick len)).length ≤ 1 := by
    unfold term
    split
    · cases pick len <;> simp
    · simp
  unfold clauses
  let xs := List.finRange (cap+1)
  have bound : (xs.flatMap fun len => term cap len (pick len)).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      exact (Nat.add_le_add (count a) ih).trans_eq (by omega)
  simpa [xs] using bound

theorem clauses_arity (cap : ℕ) (pick : (len : Fin (cap+1)) → Read len.val)
    (t : Test (resultWidth cap)) (mem : t ∈ clauses cap pick) : t.literals.length ≤ 6 := by
  obtain ⟨len,_,within⟩ := List.mem_flatMap.mp mem
  unfold term at within
  split at within
  · cases h : pick len <;> simp_all [prefixTest,suffixTest]
  · simp at within

private theorem wireValid (cap : ℕ) (j : Fin (cap+1)) (r : Result) :
    resultCode cap (some r) (valid cap j) = decide (j.val < r.output.length) := by
  simp [valid,resultCode,OwfCommit.ReversibleTransducerIO.resultBit,
    OwfCommit.ReversibleOWFReadout.readCell_valid]

private theorem wireData (cap : ℕ) (j : Fin (cap+1)) (r : Result) :
    resultCode cap (some r) (datum cap j) = readCell r.output.reverse j.val true := by
  simp [datum,resultCode,OwfCommit.ReversibleTransducerIO.resultBit]

private theorem reversed (r : Result) (len : ℕ) (h : r.output.length = len)
    (j : ℕ) (within : j < len) :
    readCell r.output.reverse (len-1-j) true = readCell r.output j true := by
  have present : j < r.output.length := by omega
  simpa only [List.reverse_reverse,readCell,List.getElem?_eq_getElem present,ite_true] using
    OwfCommit.ReversibleOWFReadout.read_reversed r.output.reverse len ⟨j,within⟩ (by simpa only [List.length_reverse] using h)

private theorem blank (out : Message) (enough : 2 ≤ out.length) :
    (blankControl out).isSome = (readCell out 0 true && !readCell out 1 true) := by
  rcases out with _ | ⟨a,_ | ⟨b,tail⟩⟩
  · simp at enough
  · simp at enough
  · cases a <;> cases b <;> rfl

private theorem blank_short (out : Message) (short : out.length < 2) :
    (blankControl out).isSome = false := by
  rcases out with _ | ⟨a,_ | ⟨b,tail⟩⟩
  · rfl
  · cases a <;> rfl
  · simp at short

private theorem prefix_exact (cap : ℕ) (len : Fin (cap+1)) (enough : 2 ≤ len.val) (r : Result) :
    (prefixTest cap len enough).eval (resultCode cap (some r)) =
      if r.output.length = len.val then (blankControl r.output).isSome else false := by
  simp only [prefixTest,Test.eval,List.all_cons,List.all_nil,resultCode_status,status,
    Option.isSome_some,wireValid,wireData,Bool.and_true]
  by_cases h : r.output.length = len.val
  · have prev : len.val-1 < len.val := by omega
    have f := reversed r len.val h 0 (by omega)
    have s := reversed r len.val h 1 (by omega)
    simp only [Nat.sub_zero] at f
    rw [show len.val-1-1 = len.val-2 by omega] at s
    simp [h,prev,f,s,blank r.output (by omega)]
  · by_cases short : r.output.length < len.val
    · have out : ¬ len.val-1 < r.output.length := by omega
      simp [h,out]
    · have out : len.val < r.output.length := by omega
      simp [h,out]

/-- The nonconstant selection addresses data after the prompt's two
header bits, in forward emission order. -/
def value (word : Message) {len : ℕ} : Read len → Bool
  | .zero => false
  | .one => true
  | .suffix i => readCell word (2+i.val) true

private theorem term_exact (cap : ℕ) (len : Fin (cap+1)) (pick : Read len.val) (r : Result) :
    eval (term cap len pick) (resultCode cap (some r)) =
      if r.output.length = len.val then (blankControl r.output).isSome && value r.output pick else false := by
  unfold term
  split
  · rename_i enough
    cases pick with
    | zero => by_cases h : r.output.length = len.val <;> simp [eval,value,h]
    | one => simp [eval,prefix_exact,value]
    | suffix i =>
      have splitTest :
          (suffixTest cap len enough i).eval (resultCode cap (some r)) =
            ((prefixTest cap len enough).eval (resultCode cap (some r)) &&
              readCell r.output.reverse (len.val-3-i.val) true) := by
        change (List.all ((prefixTest cap len enough).literals ++ [(datum cap ⟨len.val-3-i.val,by omega⟩,true)])
            (fun literal => resultCode cap (some r) literal.1 == literal.2)) = _
        rw [List.all_append]
        simp [Test.eval,wireData]
      simp only [eval,Bool.xor_false,splitTest,prefix_exact,value]
      by_cases h : r.output.length = len.val
      · simp only [h,ite_true]
        have fit := i.isLt
        have same := reversed r len.val h (2+i.val) (by omega)
        rw [show len.val-1-(2+i.val) = len.val-3-i.val by omega] at same
        rw [same]
      · simp [h]
  · rename_i short
    by_cases h : r.output.length = len.val
    · simp [eval,h,blank_short r.output (by omega)]
    · simp [eval,h]

private theorem eval_append {q : ℕ} (a b : List (Test q)) (input : Bits q) :
    eval (a++b) input = xor (eval a input) (eval b input) := by
  induction a with
  | nil => simp [eval]
  | cons h t ih => simp only [List.cons_append,eval,ih,Bool.xor_assoc]

private theorem eval_flatMap_single {q : ℕ} {A : Type} [DecidableEq A] (L : List A) (nd : L.Nodup)
    (f : A → List (Test q)) (d : A) (x : Bits q)
    (zero : ∀ i, i ≠ d → eval (f i) x = false) :
    eval (L.flatMap f) x = if d ∈ L then eval (f d) x else false := by
  induction L with
  | nil => simp [eval]
  | cons a L ih =>
    rw [List.flatMap_cons,eval_append,ih (List.nodup_cons.mp nd).2]
    by_cases h : a = d
    · subst a
      simp [(List.nodup_cons.mp nd).1]
    · simp [zero a h,Ne.symm h]

/-- The generated list of tests reads exactly the control bytes from
the actual controller result. A malformed prompt returns the zero wire. -/
theorem clauses_exact (cap : ℕ) (pick : (len : Fin (cap+1)) → Read len.val) (r : Result)
    (fit : r.output.length ≤ cap) :
    eval (clauses cap pick) (resultCode cap (some r)) =
      ((blankControl r.output).isSome && value r.output (pick ⟨r.output.length,Nat.lt_succ_of_le fit⟩)) := by
  let a : Fin (cap+1) := ⟨r.output.length,Nat.lt_succ_of_le fit⟩
  have zero : ∀ i, i ≠ a → eval (term cap i (pick i)) (resultCode cap (some r)) = false := by
    intro i ne
    rw [term_exact,ite_eq_right]
    intro eq
    exact ne (Fin.ext eq.symm)
  rw [clauses,eval_flatMap_single _ (List.nodup_finRange _) _ a _ zero]
  simp only [List.mem_finRange,ite_true,term_exact,a]

/-- A byte in the next gate query is in the public prefix, the unary
control-length field, or the control payload. -/
private def framedSuffixPick (offset : ℕ) (data : Bool) (len : ℕ) : Read len :=
  let count := len-2
  if offset < count then .one
  else if offset = count then if data then .zero else .one
  else if h : offset-count-1 < count then
    if data then .suffix ⟨offset-count-1,h⟩ else .one
  else .zero

def framedPick (headBytes : Message) (i : ℕ) (data : Bool) (len : ℕ) : Read len :=
  if i < headBytes.length then if readCell headBytes i data then .one else .zero
  else framedSuffixPick (i-headBytes.length) data len

private theorem readCell_append_left (a b : Message) (i : ℕ) (data : Bool) (hi : i < a.length) :
    readCell (a++b) i data = readCell a i data := by
  simp [readCell,List.getElem?_append_left hi]

private theorem readCell_append_right (a b : Message) (i : ℕ) (data : Bool) (hi : a.length ≤ i) :
    readCell (a++b) i data = readCell b (i-a.length) data := by
  simp [readCell,List.getElem?_append_right hi]

private theorem readCell_cons_two (a b : Bool) (c : Message) (i : ℕ) (data : Bool) :
    readCell (a::b::c) (2+i) data = readCell c i data := by
  rw [show 2+i = i+1+1 by omega]
  simp [readCell]

private theorem framedSuffixPick_word (c : Message) (offset : ℕ) (data : Bool) :
    value (true::false::c) (framedSuffixPick offset data (c.length+2)) =
      readCell (GraphWire.frame c) offset data := by
  simp only [framedSuffixPick,Nat.add_sub_cancel]
  by_cases early : offset < c.length
  · rw [ite_eq_left early, GraphWire.frame,readCell_append_left _ _ _ _ (by simpa using early)]
    simp [value,readCell,early]
  · rw [ite_eq_right early,GraphWire.frame, readCell_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt early)]
    simp only [List.length_replicate]
    by_cases boundary : offset = c.length
    · cases data <;> simp [boundary,value,readCell]
    · have eq : offset-c.length = offset-c.length-1+1 := by omega
      rw [ite_eq_right boundary]
      conv_rhs => rw [eq]
      by_cases dataFits : offset-c.length-1 < c.length
      · rw [dite_eq_left dataFits]
        cases data
        · simp [value,readCell,List.getElem?_eq_getElem dataFits]
        · change readCell (true::false::c) (2+(offset-c.length-1)) true =
            readCell (false::c) (offset-c.length-1+1) true
          exact (readCell_cons_two true false c (offset-c.length-1) true).trans (by rfl)
      · rw [dite_eq_right dataFits]
        simp [value,readCell,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt dataFits)]

theorem framedPick_word (headBytes c : Message) (i : ℕ) (data : Bool) :
    value (true::false::c) (framedPick headBytes i data (c.length+2)) =
      readCell (headBytes ++ GraphWire.frame c) i data := by
  unfold framedPick
  by_cases inside : i < headBytes.length
  · rw [ite_eq_left inside,readCell_append_left _ _ _ _ inside]
    cases readCell headBytes i data <;> rfl
  · rw [ite_eq_right inside,readCell_append_right _ _ _ _ (Nat.le_of_not_gt inside)]
    exact framedSuffixPick_word c (i-headBytes.length) data

private theorem term_timeout (cap : ℕ) (len : Fin (cap+1)) (pick : Read len.val) :
    eval (term cap len pick) (resultCode cap none) = false := by
  unfold term
  split
  · cases pick <;> simp [eval,Test.eval,prefixTest,suffixTest]
  · rfl

theorem clauses_timeout (cap : ℕ) (pick : (len : Fin (cap+1)) → Read len.val) :
    eval (clauses cap pick) (resultCode cap none) = false := by
  unfold clauses
  generalize List.finRange (cap+1) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,eval_append,term_timeout,ih]
    rfl

private theorem framedPayload_word (headBytes : Message) (i : ℕ) (data : Bool) (out : Message) :
    ((blankControl out).isSome && value out (framedPick headBytes i data out.length)) =
      readCell (((blankControl out).map (fun c => headBytes ++ GraphWire.frame c)).getD []) i data := by
  rcases out with _ | ⟨a,_ | ⟨b,c⟩⟩
  · simp [blankControl,readCell]
  · cases a <;> simp [blankControl,readCell]
  · cases a <;> cases b <;> simp [blankControl,readCell]
    simpa [readCell,Nat.add_assoc] using framedPick_word headBytes c i data

/-- Each output lane holds the forward query byte or its validity bit.
This includes aborts, which clear both lanes rather than selecting a
different gate call. -/
theorem framed_clauses_exact (cap : ℕ) (headBytes : Message) (i : ℕ) (data : Bool)
    (r : Option Result) (fit : (output r).length ≤ cap) :
    eval (clauses cap (fun len => framedPick headBytes i data len.val)) (resultCode cap r) =
      readCell (((blankControl (output r)).map (fun c => headBytes ++ GraphWire.frame c)).getD []) i data := by
  cases r with
  | none =>
    rw [clauses_timeout]
    rfl
  | some r =>
    rw [clauses_exact _ _ _ fit]
    exact framedPayload_word headBytes i data r.output

section Word

variable {q k cap : ℕ} (L : Layout q (resultWidth cap) k)
  (select : (i : Fin k) → (len : Fin (cap+1)) → Read len.val)

abbrev routingWord := word L (fun i => clauses cap (select i))

theorem routingWord_length :
    (routingWord L select).length ≤ 355 * (k * (cap+1)) := by
  have cost := word_length L (fun i => clauses cap (select i)) 6 (fun i => clauses_arity cap (select i))
  refine cost.trans (Nat.mul_le_mul_left _ ?_)
  calc
    _ ≤ ∑ _ : Fin k, (cap+1) := Finset.sum_le_sum (fun i _ => clauses_count cap (select i))
    _ = _ := by simp

theorem routed_output (r : Result) (fit : r.output.length ≤ cap) (x : Bits q)
    (loaded : read L x = resultCode cap (some r)) (i : Fin k) :
    apply L (fun j => clauses cap (select j)) x (L.output i) =
      xor (x (L.output i)) ((blankControl r.output).isSome &&
        value r.output (select i ⟨r.output.length,Nat.lt_succ_of_le fit⟩)) := by
  rw [apply_output,loaded,clauses_exact cap (select i) r fit]

noncomputable section
open scoped Classical

theorem routingWord_entry (before after : Bits q) :
    run (routingWord L select) (basis q after) (basis q before) =
      if after = apply L (fun j => clauses cap (select j)) before then 1 else 0 :=
  entry L (fun j => clauses cap (select j)) after before

end
end Word

private def gatePick (headBytes : Message) (live : Bool) (w : ℕ) (j : Fin (2*w)) (len : ℕ) : Read len :=
  if live then
    match (OwfCommit.ReversibleTransducerIO.inputCoord w).symm j with
    | .inl i => framedPick headBytes i.val false len
    | .inr i => framedPick headBytes i.val true len
  else .zero

/-- A fixed finite word routes the computed observer result to the
input area of the gate controller, with the public request prefix and
the validity bit of each input cell. -/
def gateInputWord {q cap w : ℕ} (L : Layout q (resultWidth cap) (2*w))
    (headBytes : Message) (live : Bool) :=
  routingWord L (fun j len => gatePick headBytes live w j len.val)

def gateInputBits {q cap w : ℕ} (L : Layout q (resultWidth cap) (2*w))
    (headBytes : Message) (live : Bool) (x : Bits q) : Bits q :=
  apply L (fun a => clauses cap (fun len => gatePick headBytes live w a len.val)) x

theorem gateInputWord_length {q cap w : ℕ} (L : Layout q (resultWidth cap) (2*w))
    (headBytes : Message) (live : Bool) :
    (gateInputWord L headBytes live).length ≤ 355 * (2*w*(cap+1)) :=
  routingWord_length L _

open scoped Classical in
theorem gateInputWord_entry {q cap w : ℕ} (L : Layout q (resultWidth cap) (2*w))
    (headBytes : Message) (live : Bool) (before after : Bits q) :
    run (gateInputWord L headBytes live) (basis q after) (basis q before) =
      if after = gateInputBits L headBytes live before then 1 else 0 :=
  routingWord_entry L _ before after

private theorem clauses_zero (cap : ℕ) :
    clauses cap (fun len => (.zero : Read len.val)) = [] := by
  unfold clauses
  have h (len : Fin (cap+1)) : term cap len .zero = [] := by
    unfold term
    split <;> rfl
  simp [h]

private theorem readCell_take (word : Message) (w : ℕ) (i : Fin w) (data : Bool) :
    readCell (word.take w) i.val data = readCell word i.val data := by
  simp only [readCell,List.getElem?_take,ite_eq_left i.isLt]

theorem gatePick_read (cap w : ℕ) (headBytes : Message) (live : Bool) (r : Option Result)
    (fit : (output r).length ≤ cap) :
    (fun j => eval (clauses cap (fun len => gatePick headBytes live w j len.val)) (resultCode cap r)) =
      inputCode w ((if live then ((blankControl (output r)).map (fun c => headBytes ++ GraphWire.frame c)).getD []
        else []).take w) := by
  funext j
  cases live
  · simp only [gatePick,Bool.false_eq_true,ite_false,clauses_zero,eval]
    unfold inputCode
    rcases (OwfCommit.ReversibleTransducerIO.inputCoord w).symm j with i | i <;> simp [readCell]
  · simp only [gatePick,ite_true,inputCode]
    rcases (OwfCommit.ReversibleTransducerIO.inputCoord w).symm j with i | i <;>
      simpa only [readCell_take] using framed_clauses_exact cap headBytes i.val _ r fit

/-- Link the result of the first coherent observer to the exact
initialized input cells of the registered next gate table. -/
theorem next_gate_input {q cap w : ℕ} (L : Layout q (resultWidth cap) (2*w))
    (n j : ℕ) (t : Transcript) (row : Message) (live : Bool) (r : Option Result)
    (fit : (output r).length ≤ cap) (x : Bits q) (loaded : read L x = resultCode cap r)
    (i : Fin (2*w)) :
    gateInputBits L (nextPrefix n j t row) live x (L.output i) =
      xor (x (L.output i)) (inputCode w ((queryBytes (nextQuery n j t row live r)).take w) i) := by
  rw [gateInputBits,apply_output,loaded,nextQuery_bytes]
  exact congrArg (xor (x (L.output i))) (congrFun (gatePick_read cap w (nextPrefix n j t row) live r fit) i)

end OwfCommit.CHVPivotControllerRoute
