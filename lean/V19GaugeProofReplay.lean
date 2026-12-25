import V19GaugeProofSlot
import V19ResponderProofLoop

/-! The early-exit cleanup is implemented by a fixed-period controller.
Its single state bit stays set once restoration has succeeded. -/
namespace OwfCommit.V19GaugeProof

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofChoose
open V19RoutineProofPredicate (branch)
open V19RoutineProofSum (numEq)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo transform fixed)
open V19ResponderProofLoop (loop atTick Iterate)
open V19DecodeProofLoad (gatesOf)
open V19DecodeProofList (Commands)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

section
variable {d k : ℕ} (P Q : Run Bool d k 3)

def pairStep (_ : ℕ) (b : Bool) : Plan Bool d k :=
  if b then constant true else bind P.plan 3 (fun _ => Q.plan)

private theorem clear_stopped (n : ℕ) (h : List (Bits k)) :
    (clear P Q n true).plan.word h = none := by
  cases n <;> rfl

private theorem clear_early (n : ℕ) (b : Bool) (h : List (Bits k)) (len : h.length < 6) :
    (clear P Q (n+1) b).plan.word h = (pairStep P Q 0 b).word h := by
  cases b with
  | true => rfl
  | false =>
    have l : (h.drop 3).length < 3 := by rw [List.length_drop]; omega
    simp only [clear, seq, pairStep, V19ResponderProofLocal.bind, Bool.false_eq_true, ite_false, ite_eq_left l]

private theorem clear_late (n : ℕ) (b : Bool) (h : List (Bits k)) (len : 6 ≤ h.length) :
    (clear P Q (n+1) b).plan.word h =
      (clear P Q n ((pairStep P Q 0 b).output (h.take 6))).plan.word (h.drop 6) := by
  cases b with
  | true =>
    change none = (clear P Q n true).plan.word _
    rw [clear_stopped]
  | false =>
    have l : ¬(h.drop 3).length < 3 := by rw [List.length_drop]; omega
    simp only [clear, seq, pairStep, V19ResponderProofLocal.bind, Bool.false_eq_true, ite_false,
      ite_eq_right l, ite_eq_right (by omega : ¬ h.length < 3), List.drop_take, List.drop_drop]

private theorem tick_tail (b : Bool) (h : List (Bits k)) (i : ℕ) :
    atTick b 6 (pairStep P Q) h (i+1) =
      atTick ((pairStep P Q 0 b).output (h.take 6)) 6 (pairStep P Q) (h.drop 6) i := by
  induction i with
  | zero => simp [V19ResponderProofLoop.update]
  | succ i ih =>
    rw [V19ResponderProofLoop.update, V19ResponderProofLoop.update
      ((pairStep P Q 0 b).output (h.take 6)), ih, List.drop_drop, Nat.succ_mul, add_comm 6]
    rfl

private theorem clear_inside (b : Bool) (h : List (Bits k)) (n i : ℕ)
    (hi : i < n) (lo : i*6 ≤ h.length) (lt : h.length < (i+1)*6) :
    (clear P Q n b).plan.word h =
      (pairStep P Q i (atTick b 6 (pairStep P Q) h i)).word (h.drop (i*6)) := by
  induction i generalizing n b h with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simpa using clear_early P Q n b h (by omega)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [clear_late P Q n b h (by omega), tick_tail, ih _ _ n (by omega)
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega),
        List.drop_drop, Nat.succ_mul, add_comm 6]
      rfl

theorem clear_replay (n : ℕ) (b : Bool) (h : List (Bits k)) (len : h.length < n*6) :
    (clear P Q n b).plan.word h = (loop b 6 (pairStep P Q) n).word h := by
  let i := h.length / 6
  have hi : i < n := by unfold i; omega
  have lo : i*6 ≤ h.length := by unfold i; omega
  have lt : h.length < (i+1)*6 := by unfold i; omega
  rw [V19ResponderProofLoop.inside b 6 (pairStep P Q) hi lo lt,
    clear_inside P Q b h n i hi lo lt]

end

variable {X : Type} {r d k n : X → ℕ} {u : X → Word} {b : X → Bool}
    {P Q : ∀ x, Run Bool (d x) (k x) 3}

abbrev bitCode {X : Type} (_ : X) (b : Bool) : Word := [b]
abbrev unitCode {X : Type} (_ : X) (_ : Unit) : Word := []

private theorem run_pair (fit : Fits r u) (width : Computes r u (digits k))
    (A : Serves r u (fun x => (P x).plan) (fun _ => 3) bitCode)
    (B : Serves r u (fun x => (Q x).plan) (fun _ => 3) bitCode) :
    Serves r u (fun x => bind (P x).plan 3 (fun _ => (Q x).plan)) (fun _ => 6) bitCode :=
  thenDo (m := fun _ => 3) (fun x _ => (Q x).plan) A width (number fit 3)
    (fun _ _ access _ _ _ => B.pull access)
private theorem pair_serves (fit : Fits r u) (width : Computes r u (digits k))
    (A : Serves r u (fun x => (P x).plan) (fun _ => 3) bitCode)
    (B : Serves r u (fun x => (Q x).plan) (fun _ => 3) bitCode)
    (i : X → ℕ) (bit : Computes r u (fun x => [b x])) :
    Serves r u (fun x => pairStep (P x) (Q x) (i x) (b x)) (fun _ => 6) bitCode := by
  have R := run_pair fit width A B
  constructor
  · intro Y s v a h H T lt
    apply (V19RoutineProofBit.byBit H.fit (H.get bit) (V19ResponderProofCompose.idle H.fit)
      (R.command a h H T lt)).output
    intro y
    cases e : b (a y) <;> simp [e,pairStep]
    rfl
  · intro Y s v a h H T len
    apply (V19RoutineProofBit.byBit H.fit (H.get bit) (literal H.fit [true])
      (R.output a h H T len)).output
    intro y
    cases b (a y) <;> simp [pairStep]
    rfl


theorem clear_serves (fit : Fits r u) (width : Computes r u (digits k))
    (A : Serves r u (fun x => (P x).plan) (fun _ => 3) bitCode)
    (B : Serves r u (fun x => (Q x).plan) (fun _ => 3) bitCode)
    (count : Computes r u (digits n)) (bit : Computes r u (fun x => [b x])) :
    Serves r u (fun x => (clear (P x) (Q x) (n x) (b x)).plan)
      (fun x => cleanupTicks 3 (n x)) unitCode := by
  have it : Iterate r u b n (fun _ => 6) (fun x => pairStep (P x) (Q x)) bitCode := by
    refine ⟨count, width, number fit 6, bit, ?_, ?_⟩
    · exact ⟨fun _ => 1, V19RoutineProofGrowth.const r 1, fun _ _ _ _ _ => le_rfl⟩
    · intro Y s v a i f H _ _ state
      exact pair_serves H.fit (H.get width) (A.pull H) (B.pull H) i state
  have S := V19ResponderProofLoop.serves it
  constructor
  · intro Y s v a h H R lt
    have len : ∀ y, (h y).length < n (a y)*6 := by
      intro y
      have e := lt y
      rw [cleanupTicks_eq] at e
      omega
    apply (S.command a h H R len).output
    intro y
    simp only [clear_replay _ _ _ _ _ (len y)]
  · intro Y s v a h H _ _
    exact literal H.fit []

end
end OwfCommit.V19GaugeProof
