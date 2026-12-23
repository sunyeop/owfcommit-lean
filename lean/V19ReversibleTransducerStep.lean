import V19ReversibleTransducerLogic
import V19ReversibleTransducerSemantics

/-! A bounded stack encoding of a single transducer instruction. Each
output wire is an XOR of tests on the old program counter and at most two
other input wires. The halt counter is absorbing. -/
namespace OwfCommit.V19ReversibleTransducerStep

open V19UniformWordMachine
open V19ReversibleTransducerSemantics

abbrev Label (P : Program) := Fin (P.extraLabels+1)
abbrev Stack (P : Program) := Fin (P.extraStacks+1)
abbrev Bank (P : Program) := Stack P ⊕ (Unit ⊕ Unit)
abbrev Wire (P : Program) (cap : ℕ) :=
  Option (Label P) ⊕ (Bank P × Fin (cap+1) × Bool)

abbrev pc {P : Program} {cap : ℕ} (q : Option (Label P)) : Wire P cap := .inl q
abbrev cell {P : Program} {cap : ℕ} (bank : Bank P) (i : Fin (cap+1)) (data : Bool) :
    Wire P cap := .inr (bank,i,data)
abbrev outputBank (P : Program) : Bank P := .inr (.inl ())
abbrev clockBank (P : Program) : Bank P := .inr (.inr ())

abbrev width (P : Program) (cap : ℕ) := (P.extraLabels+2) + (P.extraStacks+3) * ((cap+1)*2)

private def unitCoord : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv a := Fin.ext (Nat.lt_one_iff.mp a.isLt).symm

private def bankCoord (P : Program) : Bank P ≃ Fin (P.extraStacks+3) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr unitCoord unitCoord).trans finSumFinEquiv)).trans finSumFinEquiv

/-- A computable index for every program, stack, output and clock wire. -/
def coord (P : Program) (cap : ℕ) : Wire P cap ≃ Fin (width P cap) :=
  let pair := (Equiv.prodCongr (Equiv.refl (Fin (cap+1))) finTwoEquiv.symm).trans finProdFinEquiv
  let cells := (Equiv.prodCongr (bankCoord P) pair).trans finProdFinEquiv
  (Equiv.sumCongr (finSuccEquiv (P.extraLabels+1)).symm cells).trans finSumFinEquiv

def bankContents {P : Program} (s : Snapshot P) : Bank P → List Bool
  | .inl k => s.cells[k.val]'k.isLt
  | .inr (.inl _) => s.revOutput
  | .inr (.inr _) => List.replicate s.steps false

def readCell (xs : List Bool) (i : ℕ) (data : Bool) : Bool :=
  match xs[i]? with
  | none => false
  | some b => if data then b else true

def encodeWire {P : Program} {cap : ℕ} (s : Snapshot P) : Wire P cap → Bool
  | .inl q => decide (s.label = q)
  | .inr (k,i,data) => readCell (bankContents s k) i.val data

def encode (P : Program) (cap : ℕ) (s : Snapshot P) : Fin (width P cap) → Bool :=
  encodeWire s ∘ (coord P cap).symm

@[simp] theorem encode_coord (P : Program) (cap : ℕ) (s : Snapshot P) (w : Wire P cap) :
    encode P cap s (coord P cap w) = encodeWire s w := by simp [encode]

/-- At a pop, the last remaining encoded cell becomes invalid. -/
def Fits (P : Program) (cap : ℕ) (s : Snapshot P) : Prop :=
  ∀ k : Stack P, (bankContents s (.inl k)).length ≤ cap+1

private def top {cap : ℕ} : Fin (cap+1) := 0

private inductive Condition (P : Program) (cap : ℕ) where
  | yes
  | copy (bank : Bank P) (i : Fin (cap+1)) (data : Bool)
  | empty (s : Stack P)
  | head (s : Stack P) (b : Bool)

private def Condition.test {P : Program} {cap : ℕ} :
    Condition P cap → List (Wire P cap × Bool)
  | .yes => []
  | .copy bank i data => [(cell bank i data,true)]
  | .empty k => [(cell (.inl k) top false,false)]
  | .head k b => [(cell (.inl k) top false,true),(cell (.inl k) top true,b)]

private def when {α : Type} (p : Prop) [Decidable p] (t : α) : List α :=
  if p then [t] else []

private def pcRules {P : Program} {cap : ℕ} (old new : Option (Label P)) :
    List (Condition P cap) :=
  match old with
  | none => when (new = none) .yes
  | some l =>
    match P.table[l.val]'l.isLt with
    | .halt => when (new = none) .yes
    | .jump q | .push _ _ q | .emit _ q => when (new = some q) .yes
    | .pop k e z o => when (new = some e) (.empty k) ++
        when (new = some z) (.head k false) ++ when (new = some o) (.head k true)

private inductive Move where
  | keep
  | push (b : Bool)
  | pop

private def move {P : Program} (old : Option (Label P)) (bank : Bank P) : Move :=
  match old with
  | none => .keep
  | some l =>
    match bank with
    | .inr (.inr _) => .push false
    | .inr (.inl _) =>
      match P.table[l.val]'l.isLt with
      | .emit b _ => .push b
      | _ => .keep
    | .inl k =>
      match P.table[l.val]'l.isLt with
      | .push x b _ => if k = x then .push b else .keep
      | .pop x _ _ _ => if k = x then .pop else .keep
      | _ => .keep

private def moveRules {P : Program} {cap : ℕ} (bank : Bank P) (i : Fin (cap+1)) (data : Bool) :
    Move → List (Condition P cap)
  | .keep => [.copy bank i data]
  | .push b => Fin.cases (when ((if data then b else true) = true) .yes)
      (fun j => [.copy bank j.castSucc data]) i
  | .pop => if h : i.val+1 < cap+1 then [.copy bank ⟨i.val+1,h⟩ data] else []

private def rules {P : Program} {cap : ℕ} (old : Option (Label P)) :
    Wire P cap → List (Condition P cap)
  | .inl q => pcRules old q
  | .inr (bank,i,data) => moveRules bank i data (move old bank)

private theorem rules_count {P : Program} {cap : ℕ} (old : Option (Label P)) (w : Wire P cap) :
    (rules old w).length ≤ 3 := by
  have when_len (p : Prop) [Decidable p] (c : Condition P cap) : (when p c).length ≤ 1 := by
    unfold when
    split <;> simp
  rcases w with q | ⟨bank,i,data⟩
  · cases old with
    | none => exact (when_len _ _).trans (by decide)
    | some l =>
      cases ins : P.table[l.val]'l.isLt with
      | halt => simpa [rules,pcRules,ins] using (when_len (q = none) .yes).trans (by decide : 1 ≤ 3)
      | jump dest => simpa [rules,pcRules,ins] using (when_len (q = some dest) .yes).trans (by decide : 1 ≤ 3)
      | push _ _ dest => simpa [rules,pcRules,ins] using (when_len (q = some dest) .yes).trans (by decide : 1 ≤ 3)
      | emit _ dest => simpa [rules,pcRules,ins] using (when_len (q = some dest) .yes).trans (by decide : 1 ≤ 3)
      | pop k e z o =>
        simp only [rules,pcRules,ins,List.length_append]
        have a := when_len (q = some e) (.empty k)
        have b := when_len (q = some z) (.head k false)
        have c := when_len (q = some o) (.head k true)
        omega
  · change (moveRules bank i data (move old bank)).length ≤ 3
    cases move old bank with
    | keep => simp [moveRules]
    | push b =>
      refine Fin.cases ?_ (fun x => ?_) i
      · simpa only [moveRules, Fin.cases_zero] using (when_len (if data then b else true) .yes).trans
          (show 1 ≤ 3 by decide)
      · simp [moveRules]
    | pop =>
      change (if h : i.val+1 < cap+1 then [Condition.copy bank ⟨i.val+1,h⟩ data] else []).length ≤ 3
      split <;> simp

private def evalCondition {P : Program} {cap : ℕ} (s : Snapshot P) (c : Condition P cap) : Bool :=
  c.test.all fun (w,b) => encodeWire s w == b

private def xorConditions {P : Program} {cap : ℕ} (s : Snapshot P) (cs : List (Condition P cap)) : Bool :=
  cs.foldr (fun c rest => evalCondition s c ^^ rest) false

@[simp] private theorem eval_yes {P : Program} {cap : ℕ} (s : Snapshot P) :
    evalCondition s (.yes : Condition P cap) = true := rfl

@[simp] private theorem eval_copy {P : Program} {cap : ℕ} (s : Snapshot P) (bank : Bank P)
    (i : Fin (cap+1)) (data : Bool) :
    evalCondition s (.copy bank i data) = encodeWire s (cell bank i data) := by
  simp [evalCondition,Condition.test]

@[simp] private theorem eval_empty {P : Program} {cap : ℕ} (s : Snapshot P) (k : Stack P) :
    evalCondition s (.empty k : Condition P cap) = (s.cells[k.val]'k.isLt).isEmpty := by
  change (readCell (s.cells[k.val]'k.isLt) 0 false == false && true) = _
  generalize s.cells[k.val]'k.isLt = xs
  cases xs <;> simp [readCell]

@[simp] private theorem eval_head {P : Program} {cap : ℕ} (s : Snapshot P) (k : Stack P) (b : Bool) :
    evalCondition s (.head k b : Condition P cap) =
      ((s.cells[k.val]'k.isLt).head?).elim false (· == b) := by
  change (readCell (s.cells[k.val]'k.isLt) 0 false == true &&
    (readCell (s.cells[k.val]'k.isLt) 0 true == b && true)) = _
  generalize s.cells[k.val]'k.isLt = xs
  cases xs <;> simp [readCell]

@[simp] private theorem xor_when {P : Program} {cap : ℕ} (s : Snapshot P)
    (p : Prop) [Decidable p] (c : Condition P cap) :
    xorConditions s (when p c) = if p then evalCondition s c else false := by
  by_cases h : p <;> simp [h,when,xorConditions]

private theorem xor_append {P : Program} {cap : ℕ} (s : Snapshot P)
    (xs ys : List (Condition P cap)) :
    xorConditions s (xs ++ ys) = (xorConditions s xs ^^ xorConditions s ys) := by
  induction xs with
  | nil => simp [xorConditions]
  | cons x xs ih =>
    change (evalCondition s x ^^ xorConditions s (xs ++ ys)) =
      ((evalCondition s x ^^ xorConditions s xs) ^^ xorConditions s ys)
    rw [ih,Bool.xor_assoc]

private def Move.contents (xs : List Bool) : Move → List Bool
  | .keep => xs
  | .push b => b :: xs
  | .pop => xs.tail

private theorem bank_tick {P : Program} (s : Snapshot P) (bank : Bank P) :
    bankContents (Snapshot.tick P s) bank = (move s.label bank).contents (bankContents s bank) := by
  cases live : s.label with
  | none => simp [Snapshot.tick,live,move,Move.contents]
  | some l =>
    cases ins : P.table[l.val]'l.isLt with
    | halt =>
      rcases bank with _ | _ | _ <;>
        simp [Snapshot.tick,Program.step,live,ins,move,Move.contents,bankContents,List.replicate_succ]
    | jump dest =>
      rcases bank with _ | _ | _ <;>
        simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,move,Move.contents,
          bankContents,List.replicate_succ]
    | emit b dest =>
      rcases bank with _ | _ | _ <;>
        simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,move,Move.contents,
          bankContents,List.replicate_succ]
    | push k b dest =>
      rcases bank with x | _ | _
      · by_cases same : x = k
        · subst x
          simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,move,Move.contents,bankContents]
        · have ne : x.val ≠ k.val := fun eq => same (Fin.ext eq)
          simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,move,Move.contents,bankContents,
            same,Vector.getElem_set_ne k.isLt x.isLt ne.symm]
      · simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,move,Move.contents,bankContents]
      · simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,move,Move.contents,bankContents,
          List.replicate_succ]
    | pop k dest z o =>
      cases head : s.cells[k.val]'k.isLt with
      | nil =>
        rcases bank with x | _ | _
        · by_cases same : x = k
          · subst x
            simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,head,move,Move.contents,bankContents]
          · simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,head,move,Move.contents,bankContents,same]
        · simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,head,move,Move.contents,bankContents]
        · simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,head,move,Move.contents,bankContents,
            List.replicate_succ]
      | cons b rest =>
        rcases bank with x | _ | _
        · by_cases same : x = k
          · subst x
            simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,head,move,Move.contents,bankContents]
          · have ne : x.val ≠ k.val := fun eq => same (Fin.ext eq)
            simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,head,move,Move.contents,bankContents,
              same,Vector.getElem_set_ne k.isLt x.isLt ne.symm]
        · simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,head,move,Move.contents,bankContents]
        · simp [Snapshot.tick,Snapshot.ofConfig,Program.step,live,ins,head,move,Move.contents,bankContents,
            List.replicate_succ]

private theorem move_fit {P : Program} {cap : ℕ} (s : Snapshot P) (ok : Fits P cap s) (bank : Bank P)
    (pops : move s.label bank = .pop) : (bankContents s bank).length ≤ cap+1 := by
  rcases bank with k | _ | _
  · exact ok k
  · cases q : s.label with
    | none => simp [move,q] at pops
    | some l => cases hi : P.table[l.val]'l.isLt <;> simp [move,q,hi] at pops
  · cases q : s.label <;> simp [move,q] at pops

private theorem read_outside (xs : List Bool) (i : ℕ) (data : Bool) (outside : xs.length ≤ i) :
    readCell xs i data = false := by
  unfold readCell
  rw [List.getElem?_eq_none_iff.mpr outside]

private theorem moveRules_eval {P : Program} {cap : ℕ} (s : Snapshot P) (bank : Bank P)
    (i : Fin (cap+1)) (data : Bool) (m : Move)
    (fit : m = .pop → (bankContents s bank).length ≤ cap+1) :
    xorConditions s (moveRules bank i data m) = readCell (m.contents (bankContents s bank)) i.val data := by
  cases m with
  | keep => simp [moveRules,Move.contents,xorConditions,encodeWire]
  | push b =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases data <;> cases b <;> simp [moveRules,Move.contents,readCell]
    · simp [moveRules,Move.contents,readCell,xorConditions,encodeWire]
  | pop =>
    have popLen := fit rfl
    by_cases inside : i.val+1 < cap+1
    · simp only [moveRules,dite_eq_left inside,xorConditions,List.foldr_cons,List.foldr_nil,eval_copy,
        Bool.xor_false,encodeWire,Move.contents]
      cases bankContents s bank <;> simp [readCell]
    · have len : (bankContents s bank).tail.length ≤ i.val := by
        rw [List.length_tail]
        omega
      simp only [moveRules,dite_eq_right inside,xorConditions,List.foldr_nil,Move.contents,
        read_outside _ _ _ len]

private theorem rules_eval {P : Program} {cap : ℕ} (s : Snapshot P) (ok : Fits P cap s) (w : Wire P cap) :
    xorConditions s (rules s.label w) = encodeWire (Snapshot.tick P s) w := by
  rcases w with q | ⟨bank,i,data⟩
  · cases live : s.label with
    | none => cases q <;> simp [rules,pcRules,encodeWire,Snapshot.tick,live]
    | some l =>
      cases ins : P.table[l.val]'l.isLt with
      | halt => cases q <;> simp [rules,pcRules,encodeWire,Snapshot.tick,live,Program.step,ins]
      | jump dest => simp [rules,pcRules,encodeWire,Snapshot.tick,Snapshot.ofConfig,live,Program.step,ins,eq_comm]
      | push k b dest => simp [rules,pcRules,encodeWire,Snapshot.tick,Snapshot.ofConfig,live,Program.step,ins,eq_comm]
      | emit b dest => simp [rules,pcRules,encodeWire,Snapshot.tick,Snapshot.ofConfig,live,Program.step,ins,eq_comm]
      | pop k dest z o =>
        cases h : s.cells[k.val]'k.isLt with
        | nil =>
          simp [rules,pcRules,xor_append,encodeWire,Snapshot.tick,Snapshot.ofConfig,live,Program.step,ins,h,eq_comm]
        | cons b xs =>
          cases b <;>
            simp [rules,pcRules,xor_append,encodeWire,Snapshot.tick,Snapshot.ofConfig,live,Program.step,ins,h,eq_comm]
  · change xorConditions s (moveRules bank i data (move s.label bank)) =
      readCell (bankContents (Snapshot.tick P s) bank) i.val data
    rw [bank_tick]
    exact moveRules_eval s bank i data _ (move_fit s ok bank)

private def guarded {P : Program} {cap : ℕ} (q : Option (Label P)) (c : Condition P cap) :
    V19ReversibleTransducerLogic.Test (width P cap) where
  literals := ((pc q,true) :: c.test).map (fun x => (coord P cap x.1,x.2))
  nodup := by
    have addresses (ls : List (Wire P cap × Bool)) :
        (ls.map (fun x => (coord P cap x.1,x.2))).map Prod.fst =
          (ls.map Prod.fst).map (coord P cap) := by
      simp only [List.map_map,Function.comp_def]
    rw [addresses]
    apply List.Nodup.map (coord P cap).injective
    cases c <;> simp [Condition.test]

private theorem guarded_eval {P : Program} {cap : ℕ} (s : Snapshot P)
    (q : Option (Label P)) (c : Condition P cap) :
    (guarded q c).eval (encode P cap s) = (decide (s.label = q) && evalCondition s c) := by
  simp [guarded,V19ReversibleTransducerLogic.Test.eval,List.all_map,Function.comp_def,evalCondition,encodeWire]

private def controls (P : Program) : List (Option (Label P)) :=
  (List.finRange (P.extraLabels+2)).map (finSuccEquiv (P.extraLabels+1))

private def group {P : Program} {cap : ℕ} (w : Wire P cap) (q : Option (Label P)) :
    List (V19ReversibleTransducerLogic.Test (width P cap)) :=
  (rules q w).map (guarded q)

def clauses (P : Program) (cap : ℕ) (w : Fin (width P cap)) :
    List (V19ReversibleTransducerLogic.Test (width P cap)) :=
  (controls P).flatMap (group ((coord P cap).symm w))

def stepBits (P : Program) (cap : ℕ) (reg : Fin (width P cap) → Bool) :
    Fin (width P cap) → Bool :=
  fun w => V19ReversibleTransducerLogic.eval (clauses P cap w) reg

private theorem tests_append {m : ℕ} (x : Fin m → Bool)
    (as bs : List (V19ReversibleTransducerLogic.Test m)) :
    V19ReversibleTransducerLogic.eval (as ++ bs) x =
      (V19ReversibleTransducerLogic.eval as x ^^ V19ReversibleTransducerLogic.eval bs x) := by
  induction as with
  | nil => simp [V19ReversibleTransducerLogic.eval]
  | cons a as ih =>
    simp only [List.cons_append,V19ReversibleTransducerLogic.eval,ih,Bool.xor_assoc]

private theorem tests_map {P : Program} {cap : ℕ} (s : Snapshot P)
    (q : Option (Label P)) (cs : List (Condition P cap)) :
    V19ReversibleTransducerLogic.eval (cs.map (guarded q)) (encode P cap s) =
      if s.label = q then xorConditions s cs else false := by
  induction cs with
  | nil => simp [xorConditions,V19ReversibleTransducerLogic.eval]
  | cons c cs ih =>
    by_cases h : s.label = q <;>
      simp [V19ReversibleTransducerLogic.eval,guarded_eval,ih,xorConditions,h]

private theorem tests_groups {P : Program} {cap : ℕ} (s : Snapshot P) (w : Wire P cap)
    (qs : List (Option (Label P))) (hn : qs.Nodup) :
    V19ReversibleTransducerLogic.eval (qs.flatMap (group w)) (encode P cap s) =
      if s.label ∈ qs then xorConditions s (rules s.label w) else false := by
  induction qs with
  | nil => simp [V19ReversibleTransducerLogic.eval]
  | cons q qs ih =>
    rw [List.flatMap_cons,tests_append,ih (List.nodup_cons.mp hn).2]
    by_cases h : s.label = q
    · have absent : q ∉ qs := (List.nodup_cons.mp hn).1
      simp [group,tests_map,h,absent]
    · simp [group,tests_map,h]

/-- The Boolean circuit computes exactly one instruction of the actual
machine, including its emitted bit, stacks and first halt. -/
theorem stepBits_encode (P : Program) (cap : ℕ) (s : Snapshot P) (ok : Fits P cap s) :
    stepBits P cap (encode P cap s) = encode P cap (Snapshot.tick P s) := by
  funext w
  unfold stepBits clauses
  have nd : (controls P).Nodup :=
    List.Nodup.map (finSuccEquiv (P.extraLabels+1)).injective (List.nodup_finRange _)
  rw [tests_groups _ _ _ nd]
  have mem : s.label ∈ controls P := List.mem_map.mpr
    ⟨(finSuccEquiv (P.extraLabels+1)).symm s.label, List.mem_finRange _, Equiv.apply_symm_apply _ _⟩
  rw [ite_eq_left mem,rules_eval s ok]
  rfl

/-- Every output wire has at most three clauses per old PC position. -/
theorem clauses_count (P : Program) (cap : ℕ) (w : Fin (width P cap)) :
    (clauses P cap w).length ≤ 3 * (P.extraLabels+2) := by
  have h (qs : List (Option (Label P))) :
      (qs.flatMap (group ((coord P cap).symm w))).length ≤ 3*qs.length := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,group,List.length_map]
      have one := rules_count q ((coord P cap).symm w)
      omega
  simpa [clauses,controls] using h (controls P)

/-- Each reversible toggle tests its old PC, and at most two stack bits. -/
theorem clause_width (P : Program) (cap : ℕ) (w : Fin (width P cap))
    (C : V19ReversibleTransducerLogic.Test (width P cap)) (mem : C ∈ clauses P cap w) :
    C.literals.length ≤ 3 := by
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
  cases c <;> simp [guarded,Condition.test]

end OwfCommit.V19ReversibleTransducerStep
