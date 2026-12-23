import V19CHVPivotControllerRoute

/-! A public-prefix register and its guard may themselves be in
superposition. The same route word works for every value in those
registers and every possible halted observer result. -/
namespace OwfCommit.V19CHVPivotControllerGateInput

open ClassicalInteraction SimulatorCost V19FiniteGateSet V19UniformWordMachine V19CHVPivotController
open V19ReversibleTransducerIO V19ReversibleTransducerLogic
open V19ReversibleTransducerStep (readCell)
open V19CHVPivotControllerRoute
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19CHVPivotControllerRoute.framedSuffixPick
  OwfCommit.V19CHVPivotControllerRoute.framedSuffixPick_word
  OwfCommit.V19CHVPivotControllerRoute.readCell_append_left
  OwfCommit.V19CHVPivotControllerRoute.readCell_append_right
  OwfCommit.V19CHVPivotControllerRoute.readCell_take from V19CHVPivotControllerRoute
open private OwfCommit.V19ReversibleTransducerIO.inputCoord from V19ReversibleTransducerIO

local notation "suffixPick" => OwfCommit.V19CHVPivotControllerRoute.framedSuffixPick

abbrev inputWidth (cap p : ℕ) := resultWidth cap + (p+1)

def routingInput (cap p : ℕ) (r : Option Result) (headBits : Bits p) (live : Bool) :
    Bits (inputWidth cap p) :=
  Fin.append (resultCode cap r) (Fin.cons live headBits)

private def together {m s : ℕ} (a : Test m) (b : Test s) : Test (m+s) where
  literals := a.literals.map (fun (i,v) => (Fin.castAdd s i,v)) ++
    b.literals.map (fun (i,v) => (Fin.natAdd m i,v))
  nodup := by
    simp only [List.map_append,List.map_map,Function.comp_def]
    rw [List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · simpa only [List.map_map,Function.comp_def] using
        a.nodup.map (f := Fin.castAdd s) (fun _ _ h => by
          have values := congrArg (fun i : Fin (m+s) => i.val) h
          exact Fin.ext values)
    · simpa only [List.map_map,Function.comp_def] using
        b.nodup.map (f := Fin.natAdd m) (fun _ _ h => by
          have values := congrArg (fun i : Fin (m+s) => i.val) h
          exact Fin.ext (Nat.add_left_cancel values))
    · intro i hi j hj
      rcases List.mem_map.mp hi with ⟨⟨i,v⟩,_,rfl⟩
      rcases List.mem_map.mp hj with ⟨⟨j,z⟩,_,rfl⟩
      intro h
      have eq : i.val = m+j.val := congrArg Fin.val h
      have small := i.isLt
      omega

private theorem together_eval {m s : ℕ} (a : Test m) (b : Test s) (x : Bits m) (y : Bits s) :
    (together a b).eval (Fin.append x y) = (a.eval x && b.eval y) := by
  simp only [together,Test.eval,List.all_append,List.all_map,Function.comp_def]
  congr 1 <;> apply congrArg (fun predicate => List.all _ predicate) <;>
    funext x <;> rcases x with ⟨i,v⟩ <;> simp

private theorem controlled_eval {m s : ℕ} (a : List (Test m)) (b : Test s) (x : Bits m) (y : Bits s) :
    eval (a.map (together · b)) (Fin.append x y) = (eval a x && b.eval y) := by
  induction a with
  | nil => simp [eval]
  | cons h t ih =>
    simp only [List.map_cons,eval,together_eval,ih]
    cases h.eval x <;> cases eval t x <;> cases b.eval y <;> rfl

private def allow (p : ℕ) : Test (p+1) := ⟨[(0,true)],by simp⟩
private def allowData (p : ℕ) (j : Fin p) : Test (p+1) :=
  ⟨[(0,true),(j.succ,true)],by simp [Ne.symm (Fin.succ_ne_zero j)]⟩

private def routeClauses (cap p j : ℕ) (data : Bool) : List (Test (inputWidth cap p)) :=
  if h : j < p then
    (clauses cap (fun _ => .one)).map (together · (if data then allowData p ⟨j,h⟩ else allow p))
  else
    (clauses cap (fun len => suffixPick (j-p) data len.val)).map (together · (allow p))

private theorem routeClauses_bound (cap p j : ℕ) (data : Bool) :
    (routeClauses cap p j data).length ≤ cap+1 := by
  unfold routeClauses
  split <;> simp only [List.length_map] <;> apply clauses_count

private theorem together_arity {m s : ℕ} (a : Test m) (b : Test s) :
    (together a b).literals.length = a.literals.length+b.literals.length := by
  simp [together]

private theorem routeClauses_arity (cap p j : ℕ) (data : Bool) (t : Test (inputWidth cap p))
    (mem : t ∈ routeClauses cap p j data) : t.literals.length ≤ 8 := by
  unfold routeClauses at mem
  split at mem
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    rw [together_arity]
    have h := clauses_arity cap (fun _ => .one) a ha
    cases data <;> simp [allow,allowData] <;> omega
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    rw [together_arity]
    have h := clauses_arity cap (fun len => suffixPick (j-p) data len.val) a ha
    simp [allow]
    omega

private def routeWords (cap p w : ℕ) (j : Fin (2*w)) : List (Test (inputWidth cap p)) :=
  match (OwfCommit.V19ReversibleTransducerIO.inputCoord w).symm j with
  | .inl i => routeClauses cap p i.val false
  | .inr i => routeClauses cap p i.val true

def routeWord {q cap p w : ℕ} (L : Layout q (inputWidth cap p) (2*w)) :=
  word L (routeWords cap p w)

def routeBits {q cap p w : ℕ} (L : Layout q (inputWidth cap p) (2*w)) (x : Bits q) : Bits q :=
  apply L (routeWords cap p w) x

theorem routeWord_length {q cap p w : ℕ} (L : Layout q (inputWidth cap p) (2*w)) :
    (routeWord L).length ≤ 745 * (2*w*(cap+1)) := by
  have bound (j : Fin (2*w)) (t : Test (inputWidth cap p)) (mem : t ∈ routeWords cap p w j) :
      t.literals.length ≤ 8 := by
    unfold routeWords at mem
    split at mem <;> exact routeClauses_arity cap p _ _ t mem
  calc
    _ ≤ 745 * ∑ j : Fin (2*w), (routeWords cap p w j).length := word_length L _ 8 bound
    _ ≤ 745 * ∑ _ : Fin (2*w), (cap+1) := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ => by
      unfold routeWords
      split <;> exact routeClauses_bound cap p _ _)
    _ = _ := by simp [Nat.mul_assoc]

private theorem prompt_flag (cap : ℕ) (r : Option Result) (fit : (output r).length ≤ cap) :
    eval (clauses cap (fun _ => .one)) (resultCode cap r) = (blankControl (output r)).isSome := by
  cases r with
  | none => rw [clauses_timeout]; rfl
  | some r => rw [clauses_exact _ _ _ fit]; simp [value,output]

private theorem payload_lane (cap : ℕ) (i : ℕ) (data : Bool) (r : Option Result)
    (fit : (output r).length ≤ cap) :
    eval (clauses cap (fun len => suffixPick i data len.val)) (resultCode cap r) =
      readCell (((blankControl (output r)).map GraphWire.frame).getD []) i data :=
  by simpa only [framedPick,List.length_nil,Nat.not_lt_zero,ite_false,Nat.sub_zero,List.nil_append] using
    framed_clauses_exact cap [] i data r fit

private theorem prefix_read (p : ℕ) (headBits : Bits p) (i : ℕ) (data : Bool) (fit : i < p) :
    readCell (List.ofFn headBits) i data = (!data || headBits ⟨i,fit⟩) := by
  simp [readCell,fit]

private theorem route_exact (cap p i : ℕ) (data : Bool) (r : Option Result) (headBits : Bits p)
    (live : Bool) (fit : (output r).length ≤ cap) :
    eval (routeClauses cap p i data) (routingInput cap p r headBits live) =
      readCell (if live then ((blankControl (output r)).map
        (fun c => List.ofFn headBits ++ GraphWire.frame c)).getD [] else []) i data := by
  unfold routeClauses routingInput
  by_cases inside : i < p
  · rw [dite_eq_left inside,controlled_eval,prompt_flag cap r fit]
    have left (c : Message) (data : Bool) :
        readCell (List.ofFn headBits ++ GraphWire.frame c) i data = (!data || headBits ⟨i,inside⟩) :=
      (OwfCommit.V19CHVPivotControllerRoute.readCell_append_left (List.ofFn headBits) (GraphWire.frame c)
        i data (by simpa using inside)).trans (prefix_read p headBits i data inside)
    have empty (data : Bool) : readCell [] i data = false := rfl
    cases live <;> cases blankControl (output r) <;> cases data <;>
      simp [allow,allowData,Test.eval,left,empty]
    exact @Fin.cons_succ p (fun _ => Bool) true headBits ⟨i,inside⟩
  · rw [dite_eq_right inside,controlled_eval,payload_lane cap _ _ r fit]
    have right (c : Message) :
        readCell (List.ofFn headBits ++ GraphWire.frame c) i data = readCell (GraphWire.frame c) (i-p) data := by
      rw [OwfCommit.V19CHVPivotControllerRoute.readCell_append_right _ _ _ _
        (by simpa using Nat.le_of_not_gt inside),List.length_ofFn]
    have empty (j : ℕ) : readCell [] j data = false := rfl
    cases live <;> cases blankControl (output r) <;>
      simp [allow,Test.eval,right,empty]

/-- The same routing word writes the exact input cells for the next
table at its original clock, even when the row-dependent prefix and
the abort guard are coherent data. -/
theorem route_input {q cap p w : ℕ} (L : Layout q (inputWidth cap p) (2*w))
    (r : Option Result) (headBits : Bits p) (live : Bool) (fit : (output r).length ≤ cap)
    (x : Bits q) (loaded : read L x = routingInput cap p r headBits live) (j : Fin (2*w)) :
    let request := if live then ((blankControl (output r)).map
      (fun c => List.ofFn headBits ++ GraphWire.frame c)).getD [] else []
    apply L (routeWords cap p w) x (L.output j) =
      xor (x (L.output j)) (inputCode w (request.take w) j) := by
  dsimp only
  rw [apply_output,loaded]
  unfold routeWords inputCode
  rcases (OwfCommit.V19ReversibleTransducerIO.inputCoord w).symm j with i | i <;>
    simp only [route_exact cap p i.val _ r headBits live fit,OwfCommit.V19CHVPivotControllerRoute.readCell_take]

open scoped Classical in
theorem routeWord_entry {q cap p w : ℕ} (L : Layout q (inputWidth cap p) (2*w)) (x y : Bits q) :
    run (routeWord L) (basis q y) (basis q x) =
      if y = routeBits L x then 1 else 0 := entry L _ y x

private theorem observed_fit (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : ℕ) :
    (output (observed u n j t c a)).length ≤ (V19UniformSender.observer u).fuel n := by
  unfold observed
  rw [V19InputSizedController.read_eq]
  cases h : (V19UniformSender.observer u).run n (observerQuery u n j t c a) with
  | none => exact Nat.zero_le _
  | some r =>
    exact ((V19UniformSender.observer u).run_bounds h).1.trans
      ((V19UniformSender.observer u).run_bounds h).2

noncomputable section
open V19CHVWireOracle

/-- Consume the clocked result at the actual first fine outcome. The
reversible route holds the exact next table input, or a blank table
input when the native prompt aborts. -/
theorem next_registered_input (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ)
    (live : Transcript → Bool) (q : Coordinate (registered P u n)) (row : Message)
    (a : (V19CHVPivotColumnsNative.prompt (registered P u n) live j q row).Path)
    {qubits p : ℕ}
    (L : Layout qubits (inputWidth ((V19UniformSender.observer u).fuel n +
      (V19UniformSender.observer u).fuel n) p) (2*u.gates.fuel n))
    (prefixBits : Bits p) (header : List.ofFn prefixBits = nextPrefix n j q.1 row)
    (x : Bits qubits) (input : read L x = routingInput
      ((V19UniformSender.observer u).fuel n + (V19UniformSender.observer u).fuel n) p
      (observed u n j q.1 q.2 a.val) prefixBits (live (extendHistory q.1 row)))
    (i : Fin (2*u.gates.fuel n)) :
    routeBits L x (L.output i) =
      xor (x (L.output i))
        (inputCode (u.gates.fuel n) (V19InputSizedController.queryPrefix u.gates n
          (queryBytes (nextRequest P u n j live q row a))) i) := by
  let cap := (V19UniformSender.observer u).fuel n + (V19UniformSender.observer u).fuel n
  have fits : (output (observed u n j q.1 q.2 a.val)).length ≤ cap :=
    (observed_fit u n j q.1 q.2 a.val).trans (Nat.le_add_right _ _)
  unfold routeBits V19InputSizedController.queryPrefix nextRequest
  rw [nextQuery_bytes]
  simpa only [header] using route_input L (observed u n j q.1 q.2 a.val) prefixBits
    (live (extendHistory q.1 row)) fits x input i

end

end OwfCommit.V19CHVPivotControllerGateInput
