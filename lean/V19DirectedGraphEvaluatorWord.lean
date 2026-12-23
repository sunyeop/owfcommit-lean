import V19DirectedGraphEvaluator
import V19ReversibleTransducerIO

/-! An addressed reversible evaluator on a binary directed graph word.
Each candidate header selects an exact input length and an optional
single table entry. Disjoint headers make XOR implement the lookup. -/
namespace OwfCommit.V19DirectedGraphEvaluatorWord

open DirectedHamiltonian SimulatorCost V19FiniteGateSet
open V19DirectedGraphEvaluator
open V19ReversibleTransducerLogic (Test Layout eval)
open V19ReversibleTransducerIO (inputCode inputWire inputCode_wire)
open V19ReversibleTransducerStep (readCell)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.V19ReversibleTransducerIO.inputCoord from V19ReversibleTransducerIO

private def exactTest {m : ℕ} (required : Fin m → Option Bool) : Test m where
  literals := ((List.finRange m).filter fun i => (required i).isSome).map
    fun i => (i,(required i).getD false)
  nodup := by
    rw [List.map_map]
    change (((List.finRange m).filter fun i => (required i).isSome).map id).Nodup
    rw [List.map_id]
    exact (List.nodup_finRange m).filter _

private theorem exactTest_spec {m : ℕ} (required : Fin m → Option Bool) (x : Bits m) :
    (exactTest required).eval x = true ↔ ∀ i b, required i = some b → x i = b := by
  simp only [Test.eval,exactTest,List.all_eq_true,List.mem_map]
  constructor
  · intro h i b hit
    have found : i ∈ (List.finRange m).filter (fun j => (required j).isSome) := by simp [hit]
    have literal := h (i,(required i).getD false) ⟨i,found,rfl⟩
    simpa [hit,beq_iff_eq] using literal
  · intro h p hp
    obtain ⟨i,hi,rfl⟩ := hp
    have present := (List.mem_filter.mp hi).2
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp present
    simpa [hb,beq_iff_eq] using h i b hb

private def required (m k : ℕ) (arc : Option ℕ) (j : Fin (2*m)) : Option Bool :=
  match (OwfCommit.V19ReversibleTransducerIO.inputCoord m).symm j with
  | .inl i => if i.val+1 = inputLength k then some true
      else if i.val = inputLength k then some false else none
  | .inr i => if i.val < k then some true
      else if i.val = k then some false
      else if arc = some i.val then some true else none

@[simp] private theorem required_present (m k : ℕ) (arc : Option ℕ) (i : Fin m) :
    required m k arc (inputWire m i false) =
      if i.val+1 = inputLength k then some true else if i.val = inputLength k then some false else none := by
  simp [required,inputWire]

@[simp] private theorem required_data (m k : ℕ) (arc : Option ℕ) (i : Fin m) :
    required m k arc (inputWire m i true) =
      if i.val < k then some true else if i.val = k then some false else if arc = some i.val then some true else none := by
  simp [required,inputWire]

private def shapeTest (m k : ℕ) (arc : Option ℕ) : Test (2*m) := exactTest (required m k arc)

private theorem read_present (word : Message) (i : ℕ) : readCell word i false = true ↔ i < word.length := by
  by_cases h : i < word.length <;> simp [readCell,h]

private theorem read_absent (word : Message) (i : ℕ) : readCell word i false = false ↔ word.length ≤ i := by
  cases readValue : readCell word i false
  · exact ⟨fun _ => Nat.le_of_not_gt (fun hi => Bool.false_ne_true
      (readValue.symm.trans ((read_present word i).mpr hi))),fun _ => rfl⟩
  · constructor
    · intro no
      cases no
    · intro h
      exact (Nat.not_lt_of_ge h ((read_present word i).mp readValue)).elim

private theorem data_read (word : Message) (i : ℕ) : readCell word i true = read word i := by
  cases h : word[i]? <;> simp [readCell,V19DirectedGraphEvaluator.read,h]

private theorem shape_of_cells (word : Message) (k : ℕ)
    (ones : ∀ i < k, word[i]? = some true) (zero : word[k]? = some false) :
    ∃ tail, word = List.replicate k true ++ false :: tail := by
  induction k generalizing word with
  | zero =>
    cases word with
    | nil => simp at zero
    | cons b tail =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at zero
      exact ⟨tail,zero ▸ rfl⟩
  | succ k ih =>
    cases word with
    | nil => simp at zero
    | cons b tail =>
      have head := ones 0 (by omega)
      simp only [List.getElem?_cons_zero,Option.some.injEq] at head
      subst b
      have htail (i : ℕ) (hi : i < k) : tail[i]? = some true := ones (i+1) (by omega)
      obtain ⟨suffix,hs⟩ := ih tail htail zero
      exact ⟨suffix,by rw [hs,List.replicate_succ]; rfl⟩

private theorem prefix_read (k : ℕ) (tail : Message) {i : ℕ} (hi : i < k) :
    read (List.replicate k true ++ false::tail) i = true := by
  have hb : i < (List.replicate k true).length := by simpa using hi
  rw [V19DirectedGraphEvaluator.read,List.getElem?_append_left hb]
  simp [hi]

private theorem marker_read (k : ℕ) (tail : Message) :
    read (List.replicate k true ++ false::tail) k = false := by
  rw [V19DirectedGraphEvaluator.read,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self]
  rfl

private theorem shapeTest_spec (m k : ℕ) (arc : Option ℕ) (word : Message)
    (fit : inputLength k < m) (after : ∀ i, arc = some i → k < i ∧ i < inputLength k) :
    (shapeTest m k arc).eval (inputCode m word) = true ↔
      (∃ table, GraphWire.readUnary word = some (k,table) ∧ table.length = (k+1)*(k+1)) ∧
        arc.elim True (fun i => read word i = true) := by
  have nonzero : 0 < inputLength k := by simp [inputLength]
  have prefixFits : k < inputLength k := by simp [inputLength]; omega
  unfold shapeTest
  rw [exactTest_spec,wellFormed_iff]
  constructor
  · intro matchBits
    have last : readCell word (inputLength k-1) false = true := by
      have h := matchBits (inputWire m ⟨inputLength k-1,by omega⟩ false) true
      simpa only [inputCode_wire,required_present,show inputLength k-1+1 = inputLength k by omega,
        ite_true] using h (by simp [show inputLength k-1+1 = inputLength k by omega])
    have stop : readCell word (inputLength k) false = false := by
      have h := matchBits (inputWire m ⟨inputLength k,fit⟩ false) false
      simpa only [inputCode_wire] using h (by simp)
    have length : word.length = inputLength k := by
      have hi := (read_present word _).mp last
      have hj := (read_absent word _).mp stop
      omega
    have before (i : ℕ) (hi : i < k) : word[i]? = some true := by
      have fits : i < m := by omega
      have atCell := matchBits (inputWire m ⟨i,fits⟩ true) true (by simp [hi])
      rw [inputCode_wire,data_read] at atCell
      have same : i < word.length := by omega
      simpa [V19DirectedGraphEvaluator.read,List.getElem?_eq_getElem same] using atCell
    have zero : word[k]? = some false := by
      have fits : k < m := by omega
      have atCell := matchBits (inputWire m ⟨k,fits⟩ true) false (by simp)
      rw [inputCode_wire,data_read] at atCell
      have same : k < word.length := by omega
      simpa [V19DirectedGraphEvaluator.read,List.getElem?_eq_getElem same] using atCell
    refine ⟨⟨length,shape_of_cells word k before zero⟩,?_⟩
    cases src : arc with
    | none => trivial
    | some i =>
      have h := after i src
      have atCell := matchBits (inputWire m ⟨i,h.2.trans fit⟩ true) true (by simp [src,h.1.not_gt,h.1.ne'])
      simpa only [inputCode_wire,data_read,Option.elim_some] using atCell
  · rintro ⟨⟨length,tail,hs⟩,arcSet⟩ j value expect
    obtain ⟨i | i,rfl⟩ := (OwfCommit.V19ReversibleTransducerIO.inputCoord m).surjective j
    · change required m k arc (inputWire m i false) = some value at expect
      change inputCode m word (inputWire m i false) = value
      rw [inputCode_wire]
      rw [required_present] at expect
      by_cases last : i.val+1 = inputLength k
      · simp only [last,ite_true,Option.some.injEq] at expect
        exact expect ▸ (read_present word _).mpr (by omega)
      · by_cases stop : i.val = inputLength k
        · rw [ite_eq_right last,ite_eq_left stop] at expect
          exact (Option.some.inj expect) ▸ (read_absent word _).mpr (by omega)
        · simp [last,stop] at expect
    · change required m k arc (inputWire m i true) = some value at expect
      change inputCode m word (inputWire m i true) = value
      rw [inputCode_wire,data_read]
      rw [required_data] at expect
      by_cases beforeK : i.val < k
      · simp only [beforeK,ite_true,Option.some.injEq] at expect
        exact expect ▸ (hs.symm ▸ prefix_read k tail beforeK)
      · by_cases stop : i.val = k
        · rw [ite_eq_right beforeK,ite_eq_left stop] at expect
          exact (Option.some.inj expect) ▸ (by simpa [hs,stop] using marker_read k tail)
        · by_cases isArc : arc = some i.val
          · simp only [beforeK,stop,isArc,ite_false,ite_true,Option.some.injEq] at expect
            rw [isArc] at arcSet
            exact expect ▸ arcSet
          · simp [beforeK,stop,isArc] at expect

private def valid (word : Message) (k : ℕ) : Prop :=
  ∃ table, GraphWire.readUnary word = some (k,table) ∧ table.length = (k+1)*(k+1)

private instance validDecidable (word : Message) (k : ℕ) : Decidable (valid word k) :=
  decidable_of_iff ((GraphWire.readUnary word).any (fun (i,table) =>
    decide (i = k ∧ table.length = (k+1)*(k+1))) = true) (by
      unfold valid
      cases h : GraphWire.readUnary word with
      | none => simp
      | some value =>
        obtain ⟨i,table⟩ := value
        simp)

private def candidate (m k u v : ℕ) : List (Test (2*m)) :=
  if inputLength k < m then (lookup k u v).elim [] (fun arc => [shapeTest m k arc]) else []

private theorem candidate_eval (m k u v : ℕ) (word : Message) :
    eval (candidate m k u v) (inputCode m word) =
      if inputLength k < m ∧ valid word k then applyLookup word (lookup k u v) else false := by
  by_cases fit : inputLength k < m
  · cases h : lookup k u v with
    | none => simp [candidate,fit,h,eval,applyLookup]
    | some arc =>
      have after i (hi : arc = some i) : k < i ∧ i < inputLength k :=
        lookup_address_bounds (h.trans (congrArg some hi))
      simp only [candidate,fit,h,ite_true,Option.elim_some,eval,Bool.xor_false,true_and]
      apply Bool.eq_iff_iff.mpr
      rw [shapeTest_spec m k arc word fit after]
      unfold valid
      by_cases formed : valid word k
      · simp only [show (∃ t, GraphWire.readUnary word = some (k,t) ∧
          t.length = (k+1)*(k+1)) from formed,true_and]
        cases arc <;> simp [applyLookup]
      · simp [show ¬ (∃ t, GraphWire.readUnary word = some (k,t) ∧
          t.length = (k+1)*(k+1)) from formed]
  · simp [candidate,fit,eval]

private theorem eval_append {m : ℕ} (l r : List (Test m)) (x : Bits m) :
    eval (l++r) x = xor (eval l x) (eval r x) := by
  induction l with
  | nil => simp [eval]
  | cons _ _ ih => simp [eval,ih]

private theorem cases_eval (m u v : ℕ) (word : Message) (ks : List ℕ) (nodup : ks.Nodup)
    (tag : Option ℕ) (matchTag : ∀ k, valid word k ↔ tag = some k)
    (fit : ∀ k, tag = some k → inputLength k < m) :
    eval (ks.flatMap fun k => candidate m k u v) (inputCode m word) =
      tag.elim false (fun k => if k ∈ ks then applyLookup word (lookup k u v) else false) := by
  induction ks with
  | nil => cases tag <;> simp [eval]
  | cons k ks ih =>
    rw [List.flatMap_cons,eval_append,candidate_eval,ih (List.nodup_cons.mp nodup).2]
    cases h : tag with
    | none =>
      have skip : ¬ valid word k := (matchTag k).not.mpr (by simp [h])
      simp [skip]
    | some j =>
      by_cases same : j = k
      · subst j
        have yes := (matchTag k).mpr h
        simp [fit k h,yes,(List.nodup_cons.mp nodup).1]
      · have skip : ¬ valid word k := (matchTag k).not.mpr (by simpa only [h,Option.some.injEq] using same)
        simp [skip,same]

private def constant (m : ℕ) : Test (2*m) := ⟨[],by simp⟩

/-- At most one graph size case is selected. The first optional term
accounts for the two internal edges of the fallback graph. -/
def formula (m u v : ℕ) : List (Test (2*m)) :=
  (if base u v then [constant m] else []) ++ (List.range m).flatMap (fun k => candidate m k u v)

theorem formula_eval (m u v : ℕ) (word : Message) (bound : word.length < m) :
    eval (formula m u v) (inputCode m word) = answer word u v := by
  have constant_eval : eval (if base u v then [constant m] else []) (inputCode m word) = base u v := by
    cases base u v <;> simp [eval,constant,Test.eval]
  rw [formula,eval_append,constant_eval]
  unfold answer
  cases hr : GraphWire.readUnary word with
  | none =>
    refine congrArg (xor (base u v)) (cases_eval m u v word (List.range m) List.nodup_range none ?_ ?_)
    · intro k
      simp [valid,hr]
    · simp
  | some pair =>
    obtain ⟨k,table⟩ := pair
    by_cases formed : table.length = (k+1)*(k+1)
    · have validK : valid word k := ⟨table,hr,formed⟩
      have length := (wellFormed_iff word k).mp validK
      have fits : inputLength k < m := length.1 ▸ bound
      have mem : k ∈ List.range m := List.mem_range.mpr (by unfold inputLength at fits; omega)
      dsimp only
      rw [ite_eq_left formed]
      refine congrArg (xor (base u v)) ((cases_eval m u v word (List.range m) List.nodup_range (some k) ?_ ?_).trans ?_)
      · intro j
        constructor
        · rintro ⟨rest,decoded,_⟩
          exact congrArg some (congrArg Prod.fst (Option.some.inj (hr.symm.trans decoded)))
        · intro same
          obtain rfl := Option.some.inj same.symm
          exact validK
      · intro j hj
        obtain rfl := Option.some.inj hj.symm
        exact fits
      · exact ite_eq_left mem
    · dsimp only
      rw [ite_eq_right formed]
      refine congrArg (xor (base u v)) (cases_eval m u v word (List.range m) List.nodup_range none ?_ ?_)
      · intro j
        unfold valid
        constructor
        · rintro ⟨rest,decoded,size⟩
          rw [hr] at decoded
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj decoded)
          exact (formed size).elim
        · simp
      · simp

private theorem test_arity (m k : ℕ) (arc : Option ℕ) : (shapeTest m k arc).literals.length ≤ 2*m := by
  simp only [shapeTest,exactTest,List.length_map]
  exact (List.length_filter_le ..).trans_eq List.length_finRange

private theorem candidate_count (m k u v : ℕ) : (candidate m k u v).length ≤ 1 := by
  unfold candidate
  split
  · cases lookup k u v <;> simp
  · simp

private theorem formula_count (m u v : ℕ) : (formula m u v).length ≤ m+1 := by
  have each (ks : List ℕ) : (ks.flatMap fun k => candidate m k u v).length ≤ ks.length := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      exact (Nat.add_le_add (candidate_count m k u v) ih).trans_eq (Nat.add_comm _ _)
  have h := each (List.range m)
  rw [List.length_range] at h
  unfold formula
  rw [List.length_append]
  cases base u v <;> simp only [Bool.false_eq_true,ite_true,ite_false,List.length_nil,List.length_singleton] <;> omega

private theorem formula_arity (m u v : ℕ) (t : Test (2*m)) (mem : t ∈ formula m u v) :
    t.literals.length ≤ 2*m := by
  rcases List.mem_append.mp mem with init | main
  · cases h : base u v <;> simp [h,constant] at init
    subst t
    exact Nat.zero_le _
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp main
    unfold candidate at hk
    split at hk
    · cases val : lookup k u v <;> simp [val] at hk
      subst t
      exact test_arity ..
    · simp at hk

open V19OpeningControlledGate (Word)

/-- A literal addressed word that updates one dirty target bit for a
fixed public pair of endpoint addresses. The graph word remains available. -/
def word {q m : ℕ} (L : Layout q (2*m) 1) (u v : ℕ) : Word q :=
  V19ReversibleTransducerLogic.word L (fun _ => formula m u v)

def raw {q m : ℕ} (L : Layout q (2*m) 1) (u v : ℕ) : List RawStep :=
  V19ReversibleTransducerLogic.raw L (fun _ => formula m u v)

@[simp] theorem decode_raw {q m : ℕ} (L : Layout q (2*m) 1) (u v : ℕ) :
    (raw L u v).mapM (decodeStep q) = some (word L u v) :=
  V19ReversibleTransducerLogic.decode_raw L (fun _ => formula m u v)

theorem word_length {q m : ℕ} (L : Layout q (2*m) 1) (u v : ℕ) :
    (word L u v).length ≤ (2*(2*m)+(2*m+1)^3)*(m+1) := by
  unfold word
  have h := V19ReversibleTransducerLogic.word_length L (fun _ => formula m u v) (2*m)
    (fun _ t mem => formula_arity m u v t mem)
  rw [Fintype.sum_unique] at h
  exact h.trans (Nat.mul_le_mul_left _ (formula_count m u v))

noncomputable section

/-- The addressed gates preserve every other wire, including borrowed
work, and read malformed inputs with the directed decoder's fallback. -/
theorem word_entry {q m : ℕ} (L : Layout q (2*m) 1) (u v : ℕ)
    (input : Message) (bound : input.length < m) (x y : Bits q)
    (loaded : V19ReversibleTransducerLogic.read L x = inputCode m input) :
    run (word L u v) (basis q y) (basis q x) =
      if y = Function.update x (L.output 0) (xor (x (L.output 0)) (targetBit input u v)) then 1 else 0 := by
  rw [word,V19ReversibleTransducerLogic.entry]
  congr 1
  congr 1
  funext i
  by_cases h : i = L.output 0
  · subst i
    rw [Function.update_self,V19ReversibleTransducerLogic.apply_output,loaded,formula_eval m u v input bound,answer_eq]
  · rw [Function.update_of_ne h,V19ReversibleTransducerLogic.apply_other]
    intro j
    exact Subsingleton.elim j 0 ▸ h

end

end OwfCommit.V19DirectedGraphEvaluatorWord
