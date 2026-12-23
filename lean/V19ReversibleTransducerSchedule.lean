import V19ReversibleTransducerLogic
import V19ReversibleTransducerUncompute

/-! A reversible bounded schedule allocates one fresh snapshot per round.
Only the requested result wires are copied before reversing the schedule. -/
namespace OwfCommit.V19ReversibleTransducerSchedule

open Matrix SimulatorCost V19FiniteGateSet
open V19OpeningControlledGate (Word)
open V19ReversibleTransducerLogic (Layout Test)
open V19ReversibleTransducerUncompute (Realizes realizes_append uncompute_entry uncompute_length)
open scoped BigOperators

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

structure Network (m d k : ℕ) where
  initial : Fin d → List (Test m)
  advance : Fin d → List (Test d)
  result : Fin k → List (Test d)

def size (m d k fuel : ℕ) : ℕ := m+(fuel+1)*d+k+1

private def inputWire (m d k fuel : ℕ) : Fin m ↪ Fin (size m d k fuel) :=
  Fin.castLEEmb (by unfold size; omega)

private def outputWire (m d k fuel : ℕ) : Fin k ↪ Fin (size m d k fuel) where
  toFun i := ⟨m+(fuel+1)*d+i.val,by have := i.isLt; unfold size; omega⟩
  inj' := by
    intro i j eq
    have h := congrArg Fin.val eq
    apply Fin.ext
    change m+(fuel+1)*d+i.val = m+(fuel+1)*d+j.val at h
    omega

private def slot (m d k fuel : ℕ) (t : Fin (fuel+1)) : Fin d ↪ Fin (size m d k fuel) where
  toFun i := ⟨m+t.val*d+i.val,by
    have less := Nat.mul_le_mul_right d (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at less
    have := i.isLt
    unfold size
    omega⟩
  inj' := by
    intro i j eq
    have h := congrArg Fin.val eq
    apply Fin.ext
    change m+t.val*d+i.val = m+t.val*d+j.val at h
    omega

private def spare (m d k fuel : ℕ) : Fin (size m d k fuel) := Fin.last (m+(fuel+1)*d+k)

private theorem slot_low {m d k fuel : ℕ} (t : Fin (fuel+1)) (i : Fin d) :
    m ≤ (slot m d k fuel t i).val := by change m ≤ m+t.val*d+i.val; omega

private theorem slot_high {m d k fuel : ℕ} (t : Fin (fuel+1)) (i : Fin d) :
    (slot m d k fuel t i).val < m+(fuel+1)*d := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt t.isLt)
  rw [Nat.succ_mul] at h
  have := i.isLt
  change m+t.val*d+i.val < _
  omega

private theorem slot_lt {m d k fuel : ℕ} {a b : Fin (fuel+1)} (h : a < b) (i j : Fin d) :
    (slot m d k fuel a i).val < (slot m d k fuel b j).val := by
  have h' := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (show a.val < b.val from h))
  rw [Nat.succ_mul] at h'
  have := i.isLt
  change m+a.val*d+i.val < m+b.val*d+j.val
  omega

private theorem input_slot {m d k fuel : ℕ} (i : Fin m) (t : Fin (fuel+1)) (j : Fin d) :
    inputWire m d k fuel i ≠ slot m d k fuel t j := by
  intro eq
  have h := congrArg Fin.val eq
  have low := slot_low t j (m := m) (k := k)
  change i.val = _ at h
  omega

private theorem slot_output {m d k fuel : ℕ} (t : Fin (fuel+1)) (i : Fin d) (j : Fin k) :
    slot m d k fuel t i ≠ outputWire m d k fuel j := by
  intro eq
  have h := congrArg Fin.val eq
  have high := slot_high t i (m := m) (k := k)
  change _ = m+(fuel+1)*d+j.val at h
  omega

private theorem input_output {m d k fuel : ℕ} (i : Fin m) (j : Fin k) :
    inputWire m d k fuel i ≠ outputWire m d k fuel j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = m+(fuel+1)*d+j.val at h
  omega

private theorem input_spare {m d k fuel : ℕ} (i : Fin m) :
    inputWire m d k fuel i ≠ spare m d k fuel := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = m+(fuel+1)*d+k at h
  omega

private theorem slot_spare {m d k fuel : ℕ} (t : Fin (fuel+1)) (i : Fin d) :
    slot m d k fuel t i ≠ spare m d k fuel := by
  intro eq
  have h := congrArg Fin.val eq
  have high := slot_high t i (m := m) (k := k)
  change _ = m+(fuel+1)*d+k at h
  omega

private theorem output_spare {m d k fuel : ℕ} (i : Fin k) :
    outputWire m d k fuel i ≠ spare m d k fuel := by
  intro eq
  have h := congrArg Fin.val eq
  change m+(fuel+1)*d+i.val = m+(fuel+1)*d+k at h
  omega

private def firstLayout (m d k fuel : ℕ) : Layout (size m d k fuel) m d :=
  ⟨inputWire m d k fuel,slot m d k fuel 0,spare m d k fuel,
    fun i j => input_slot i 0 j,input_spare,slot_spare 0⟩

private def roundLayout (m d k fuel : ℕ) (t : Fin fuel) : Layout (size m d k fuel) d d :=
  ⟨slot m d k fuel t.castSucc,slot m d k fuel t.succ,spare m d k fuel,
    fun i j eq => (Nat.ne_of_lt (slot_lt (show t.castSucc < t.succ from Nat.lt_succ_self _) i j)) (congrArg Fin.val eq),
    slot_spare t.castSucc,slot_spare t.succ⟩

private def lastLayout (m d k fuel : ℕ) : Layout (size m d k fuel) d k :=
  ⟨slot m d k fuel (Fin.last fuel),outputWire m d k fuel,spare m d k fuel,
    slot_output (Fin.last fuel),slot_spare (Fin.last fuel),output_spare⟩

def initialBits {m d k fuel : ℕ} (x : Bits m) (y : Bits k) : Bits (size m d k fuel) := fun i =>
  if h : i.val < m then x ⟨i.val,h⟩ else
  if h : i.val < m+(fuel+1)*d+k ∧ m+(fuel+1)*d ≤ i.val then
    y ⟨i.val-(m+(fuel+1)*d),by omega⟩ else false

private theorem start_input {m d k fuel : ℕ} (x : Bits m) (y : Bits k) (i : Fin m) :
    initialBits (d := d) (fuel := fuel) x y (inputWire m d k fuel i) = x i := by
  change (if h : i.val < m then x ⟨i.val,h⟩ else _) = _
  rw [dite_eq_left i.isLt]

private theorem start_slot {m d k fuel : ℕ} (x : Bits m) (y : Bits k) (t : Fin (fuel+1)) (i : Fin d) :
    initialBits x y (slot m d k fuel t i) = false := by
  have lo := slot_low t i (m := m) (k := k)
  have hi := slot_high t i (m := m) (k := k)
  rw [initialBits,dite_eq_right (by omega),dite_eq_right (by omega)]

private theorem start_output {m d k fuel : ℕ} (x : Bits m) (y : Bits k) (j : Fin k) :
    initialBits x y (outputWire m d k fuel j) = y j := by
  have := j.isLt
  have h : ¬(outputWire m d k fuel j).val < m := by change ¬ _+_+_ < _; omega
  have g : (outputWire m d k fuel j).val < m+(fuel+1)*d+k ∧
      m+(fuel+1)*d ≤ (outputWire m d k fuel j).val := by
    change m+(fuel+1)*d+j.val < _ ∧ _ ≤ m+(fuel+1)*d+j.val
    omega
  rw [initialBits,dite_eq_right h,dite_eq_left g]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel_left _ _)

private theorem start_other {m d k fuel : ℕ} (x : Bits m) (y y' : Bits k) (a : Fin (size m d k fuel))
    (outside : ∀ j, a ≠ outputWire m d k fuel j) :
    initialBits x y a = initialBits x y' a := by
  unfold initialBits
  split
  · rfl
  · have h : ¬(a.val < m+(fuel+1)*d+k ∧ m+(fuel+1)*d ≤ a.val) := by
      intro yes
      let j : Fin k := ⟨a.val-(m+(fuel+1)*d),by omega⟩
      apply outside j
      apply Fin.ext
      change a.val = m+(fuel+1)*d+(a.val-(m+(fuel+1)*d))
      omega
    rw [dite_eq_right h,dite_eq_right h]

variable {m d k : ℕ} (N : Network m d k) (fuel : ℕ)

private def rounds : (t : ℕ) → t ≤ fuel → Word (size m d k fuel)
  | 0,_ => []
  | t+1,h => rounds t (by omega) ++
    V19ReversibleTransducerLogic.word (roundLayout m d k fuel ⟨t,by omega⟩) N.advance

private def trace : (t : ℕ) → t ≤ fuel → Bits (size m d k fuel) → Bits (size m d k fuel)
  | 0,_ => V19ReversibleTransducerLogic.apply (firstLayout m d k fuel) N.initial
  | t+1,h => fun x => V19ReversibleTransducerLogic.apply (roundLayout m d k fuel ⟨t,by omega⟩)
    N.advance (trace t (by omega) x)

private def body (t : ℕ) (h : t ≤ fuel) : Word (size m d k fuel) :=
  V19ReversibleTransducerLogic.word (firstLayout m d k fuel) N.initial ++ rounds N fuel t h

private def readState (m d k fuel : ℕ) (t : Fin (fuel+1)) (x : Bits (size m d k fuel)) : Bits d :=
  fun i => x (slot m d k fuel t i)

def advanceBits (x : Bits d) : Bits d := fun i => V19ReversibleTransducerLogic.eval (N.advance i) x

def computed (x : Bits m) : Bits d := fun i => V19ReversibleTransducerLogic.eval (N.initial i) x

def decodedBits (x : Bits m) : Bits k :=
  fun i => V19ReversibleTransducerLogic.eval (N.result i) ((advanceBits N)^[fuel] (computed N x))

private theorem trace_future (x : Bits m) (y : Bits k) (t : ℕ) (h : t ≤ fuel) (u : Fin (fuel+1))
    (future : t < u.val) (i : Fin d) :
    trace N fuel t h (initialBits x y) (slot m d k fuel u i) = false := by
  induction t with
  | zero =>
    rw [trace,V19ReversibleTransducerLogic.apply_other]
    · exact start_slot x y u i
    · intro j
      exact (Nat.ne_of_lt (slot_lt (show (0 : Fin (fuel+1)) < u from future) j i)).symm ∘ congrArg Fin.val
  | succ t ih =>
    rw [trace]
    dsimp only
    rw [V19ReversibleTransducerLogic.apply_other]
    · exact ih (by omega) (by omega)
    · intro j
      have earlier : (⟨t,by omega⟩ : Fin fuel).succ < u := future
      exact (Nat.ne_of_lt (slot_lt earlier j i)).symm ∘ congrArg Fin.val

private theorem trace_state (x : Bits m) (y : Bits k) (t : ℕ) (h : t ≤ fuel) :
    readState m d k fuel ⟨t,by omega⟩ (trace N fuel t h (initialBits x y)) =
      (advanceBits N)^[t] (computed N x) := by
  induction t with
  | zero =>
    funext i
    change V19ReversibleTransducerLogic.apply (firstLayout m d k fuel) N.initial (initialBits x y)
      ((firstLayout m d k fuel).output i) = _
    rw [V19ReversibleTransducerLogic.apply_output]
    have raw : V19ReversibleTransducerLogic.read (firstLayout m d k fuel) (initialBits x y) = x :=
      funext (start_input x y)
    have blank : initialBits x y ((firstLayout m d k fuel).output i) = false := start_slot x y 0 i
    rw [raw,blank,Bool.false_xor]
    rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    let Q := roundLayout m d k fuel (⟨t,by omega⟩ : Fin fuel)
    funext i
    change V19ReversibleTransducerLogic.apply Q N.advance (trace N fuel t (by omega) (initialBits x y))
      (Q.output i) = _
    rw [V19ReversibleTransducerLogic.apply_output]
    have blank : trace N fuel t (by omega) (initialBits x y) (Q.output i) = false :=
      trace_future N fuel x y t (by omega) (⟨t+1,by omega⟩ : Fin (fuel+1)) (Nat.lt_succ_self _) i
    have old : V19ReversibleTransducerLogic.read Q (trace N fuel t (by omega) (initialBits x y)) =
        (advanceBits N)^[t] (computed N x) := ih (by omega)
    rw [blank,old,Bool.false_xor]
    rfl

private theorem trace_output (x : Bits m) (y : Bits k) (t : ℕ) (h : t ≤ fuel) (j : Fin k) :
    trace N fuel t h (initialBits x y) (outputWire m d k fuel j) = y j := by
  induction t with
  | zero =>
    rw [trace,V19ReversibleTransducerLogic.apply_other]
    · exact start_output x y j
    · intro i; exact (slot_output 0 i j).symm
  | succ t ih =>
    rw [trace]
    dsimp only
    rw [V19ReversibleTransducerLogic.apply_other]
    · exact ih (by omega)
    · intro i; exact (slot_output (Fin.succ (⟨t,by omega⟩ : Fin fuel)) i j).symm

private theorem apply_agrees {a b : ℕ} (L : Layout (size m d k fuel) a b) (F : Fin b → List (Test a))
    (x y : Bits (size m d k fuel))
    (inputOutside : ∀ i j, L.input i ≠ outputWire m d k fuel j)
    (agree : ∀ z, (∀ j, z ≠ outputWire m d k fuel j) → x z = y z)
    (z : Fin (size m d k fuel)) (outside : ∀ j, z ≠ outputWire m d k fuel j) :
    V19ReversibleTransducerLogic.apply L F x z = V19ReversibleTransducerLogic.apply L F y z := by
  by_cases h : z ∈ Set.range L.output
  · obtain ⟨i,rfl⟩ := h
    have reads : V19ReversibleTransducerLogic.read L x = V19ReversibleTransducerLogic.read L y :=
      funext (fun j => agree _ (inputOutside j))
    rw [V19ReversibleTransducerLogic.apply_output,V19ReversibleTransducerLogic.apply_output,
      agree _ outside,reads]
  · have ho : ∀ i, z ≠ L.output i := fun i he => h ⟨i,he.symm⟩
    rw [V19ReversibleTransducerLogic.apply_other L F x z ho,V19ReversibleTransducerLogic.apply_other L F y z ho]
    exact agree z outside

private theorem trace_other (x : Bits m) (y y' : Bits k) (t : ℕ) (h : t ≤ fuel) :
    ∀ a, (∀ j, a ≠ outputWire m d k fuel j) →
      trace N fuel t h (initialBits x y) a = trace N fuel t h (initialBits x y') a := by
  induction t with
  | zero =>
    simp only [trace]
    exact apply_agrees fuel _ _ _ _ input_output (fun a => start_other x y y' a)
  | succ t ih =>
    simp only [trace]
    exact apply_agrees fuel _ _ _ _ (slot_output (Fin.castSucc (⟨t,by omega⟩ : Fin fuel))) (ih (by omega))

private theorem body_entry (t : ℕ) (h : t ≤ fuel) : Realizes (body N fuel t h) (trace N fuel t h) := by
  induction t with
  | zero =>
    simpa only [body,rounds,List.append_nil,trace,Realizes] using
      V19ReversibleTransducerLogic.entry (firstLayout m d k fuel) N.initial
  | succ t ih =>
    have done := realizes_append (ih (by omega))
      (V19ReversibleTransducerLogic.entry (roundLayout m d k fuel ⟨t,by omega⟩) N.advance)
    simpa only [body,rounds,trace,List.append_assoc,Function.comp_def] using done

private def reverseWord {q : ℕ} (w : Word q) : Word q := w.reverse.map fun g => (g.1,!g.2)

/-- Build and reverse the same physical gate word after copying the result. -/
def compile : Word (size m d k fuel) :=
  let bodyWord := body N fuel fuel le_rfl
  bodyWord ++ V19ReversibleTransducerLogic.word (lastLayout m d k fuel) N.result ++ reverseWord bodyWord

theorem compile_entry (x : Bits m) (y : Bits k) (a : Bits (size m d k fuel)) :
    run (compile N fuel) (basis _ a) (basis _ (initialBits x y)) =
      if a = initialBits x (fun j => xor (y j) (decodedBits N fuel x j)) then 1 else 0 := by
  let y' : Bits k := fun j => xor (y j) (decodedBits N fuel x j)
  change _ = if a = initialBits x y' then 1 else 0
  apply uncompute_entry (body_entry N fuel fuel le_rfl)
    (V19ReversibleTransducerLogic.entry (lastLayout m d k fuel) N.result)
  funext z
  by_cases h : z ∈ Set.range (outputWire m d k fuel)
  · obtain ⟨j,rfl⟩ := h
    change V19ReversibleTransducerLogic.apply (lastLayout m d k fuel) N.result
      (trace N fuel fuel le_rfl (initialBits x y)) ((lastLayout m d k fuel).output j) = _
    rw [V19ReversibleTransducerLogic.apply_output]
    change xor (trace N fuel fuel le_rfl (initialBits x y) (outputWire m d k fuel j))
      (V19ReversibleTransducerLogic.eval (N.result j) (readState m d k fuel (Fin.last fuel)
        (trace N fuel fuel le_rfl (initialBits x y)))) = _
    have finalState : readState m d k fuel (Fin.last fuel) (trace N fuel fuel le_rfl (initialBits x y)) =
        (advanceBits N)^[fuel] (computed N x) := trace_state N fuel x y fuel le_rfl
    rw [trace_output,trace_output,finalState]
    rfl
  · have outside : ∀ j, z ≠ outputWire m d k fuel j := fun j eq => h ⟨j,eq.symm⟩
    rw [V19ReversibleTransducerLogic.apply_other _ _ _ _ outside]
    exact trace_other N fuel x y y' fuel le_rfl z outside

theorem compile_length (initBound stepBound resultBound : ℕ)
    (init : ∑ i, (N.initial i).length ≤ initBound)
    (step : ∑ i, (N.advance i).length ≤ stepBound)
    (out : ∑ i, (N.result i).length ≤ resultBound)
    (ia : ∀ i t, t ∈ N.initial i → t.literals.length ≤ 3)
    (sa : ∀ i t, t ∈ N.advance i → t.literals.length ≤ 3)
    (oa : ∀ i t, t ∈ N.result i → t.literals.length ≤ 3) :
    (compile N fuel).length ≤ 2*(70*initBound+fuel*(70*stepBound))+70*resultBound := by
  have rb (t : ℕ) (h : t ≤ fuel) : (rounds N fuel t h).length ≤ t*(70*stepBound) := by
    induction t with
    | zero => simp [rounds]
    | succ t ih =>
      rw [rounds,List.length_append,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega))
        ((V19ReversibleTransducerLogic.word_length_le_70 _ _ sa).trans (Nat.mul_le_mul_left _ step))
  rw [compile,show ∀ w : Word (size m d k fuel), reverseWord w = backward w from fun _ => rfl,
    uncompute_length,body,List.length_append]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    ((V19ReversibleTransducerLogic.word_length_le_70 _ _ ia).trans (Nat.mul_le_mul_left _ init)) (rb _ _)))
    ((V19ReversibleTransducerLogic.word_length_le_70 _ _ oa).trans (Nat.mul_le_mul_left _ out))

end OwfCommit.V19ReversibleTransducerSchedule
