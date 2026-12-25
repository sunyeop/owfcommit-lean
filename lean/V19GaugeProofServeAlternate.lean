import V19GaugeProofServes
import V19GaugeProofInstall

/-! Every pair of probes contributes two bits to a growing transcript.
Replay six time slots per pair, keeping the public transcript as state. -/
namespace OwfCommit.V19GaugeProof.Alternate

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofChoose
open V19RoutineProofSum (numEq)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo transform fixed)
open V19ResponderProofLoop (loop atTick Iterate inside update)
open V19GaugeProof
open V19CircuitProofPacket (cat)
open scoped Classical

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

section Pair
variable {d k : ℕ} (P Q : Run Bool d k 3)

def record (_ : ℕ) (w : Word) : Plan Word d k :=
  bind P.plan 3 fun a => V19ResponderProofLocal.map Q.plan fun b => w ++ ([a] ++ [b])

def events (h : List (Bits k)) :=
  [(P.plan.output (h.take 3)),(Q.plan.output ((h.drop 3).take 3))]

theorem append_pair (h : List (Bits k)) (n : ℕ) :
    atTick [] 6 (record P Q) h (n+1) =
      atTick [] 6 (record P Q) h n ++ events P Q (h.drop (n*6)) := by
  rw [update]
  simp [record,V19ResponderProofLocal.bind,V19ResponderProofLocal.map,events,List.take_take,List.drop_take]

theorem growing (h : List (Bits k)) (n : ℕ) :
    (atTick [] 6 (record P Q) h n).length = n*2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [append_pair,List.length_append,ih,Nat.succ_mul]; rfl

theorem shift_pair (h : List (Bits k)) (n : ℕ) :
    atTick [] 6 (record P Q) h (n+1) =
      events P Q h ++ atTick [] 6 (record P Q) (h.drop 6) n := by
  induction n with
  | zero => simp [append_pair]
  | succ n ih =>
    rw [append_pair,ih,append_pair _ _ (h.drop 6), List.append_assoc,List.drop_drop,Nat.succ_mul,
      add_comm 6]

theorem playback (h : List (Bits k)) (n : ℕ) :
    List.ofFn ((alternating (2*n) P Q).plan.output h) =
      atTick [] 6 (record P Q) h n := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,alternating,alternating,shift_pair]
    simp only [seq,changeLabel,V19ResponderProofLocal.bind,V19ResponderProofLocal.map,List.ofFn_cons,
      List.drop_drop]
    rw [show (3:ℕ)+3 = 6 from rfl, ih]
    rfl

theorem replay_at (h : List (Bits k)) (n i : ℕ)
    (hi : i < n) (lo : i*6 ≤ h.length) (lt : h.length < (i+1)*6) :
    (alternating (2*n) P Q).plan.word h =
      (record P Q i (atTick [] 6 (record P Q) h i)).word (h.drop (i*6)) := by
  induction i generalizing n h with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have B : (h.drop 3).length < 3 := by rw [List.length_drop]; omega
      rw [Nat.mul_succ, alternating, alternating]
      simp only [record,seq,changeLabel,V19ResponderProofLocal.map,V19ResponderProofLocal.bind,ite_eq_left B,
        Nat.zero_mul,List.drop_zero]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have B : ¬(h.drop 3).length < 3 := by rw [List.length_drop]; omega
      rw [Nat.mul_succ,alternating,alternating]
      simp only [seq,changeLabel,V19ResponderProofLocal.map,V19ResponderProofLocal.bind,ite_eq_right B,
        ite_eq_right (by omega : ¬ h.length < 3),List.drop_drop]
      rw [ih (h.drop (3+3)) n (by omega) (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega),List.drop_drop,Nat.succ_mul, add_comm (3+3)]
      rfl

end Pair

variable {X : Type} {r d k n : X → ℕ} {u : X → Word}
    {P Q : ∀ x, Run Bool (d x) (k x) 3}

abbrev encode {X : Type} (_ : X) (w : Word) := w
abbrev sequence {X : Type} {n : ℕ} (_ : X) (h : Bits n) := List.ofFn h

theorem record_serves (fit : Fits r u) (width : Computes r u (digits k))
    (A : Serves r u (fun x => (P x).plan) (fun _ => 3) bitCode)
    (B : Serves r u (fun x => (Q x).plan) (fun _ => 3) bitCode)
    (i : X → ℕ) {w : X → Word} (W : Computes r u w) :
    Serves r u (fun x => record (P x) (Q x) (i x) (w x)) (fun _ => 6) encode := by
  apply thenDo (m := fun _ => 3) (fun x a => V19ResponderProofLocal.map (Q x).plan
    fun b => w x ++ ([a] ++ [b])) A width (number fit 3)
  intro Y s v a hist H _ _ C
  exact transform (fun y b => w (a y) ++ ([(P (a y)).plan.output (hist y)] ++ [b])) (B.pull H)
    (fun _ _ G F => cat G.fit (G.get (H.get W)) (cat G.fit (G.get C) F))

theorem alternating_serves (fit : Fits r u) (width : Computes r u (digits k))
    (A : Serves r u (fun x => (P x).plan) (fun _ => 3) bitCode)
    (B : Serves r u (fun x => (Q x).plan) (fun _ => 3) bitCode)
    (N : Computes r u (digits n)) :
    Serves r u (fun x => (alternating (2*n x) (P x) (Q x)).plan)
      (fun x => ticks 3 (2*n x)) (fun _ h => List.ofFn h) := by
  have model : Iterate r u (fun _ => ([] : Word)) n (fun _ => 6)
      (fun x => record (P x) (Q x)) encode := by
    refine ⟨N,width,number fit 6,literal fit [],?_,?_⟩
    · refine ⟨fun x => n x*2, size fit (times fit N (number fit 2)),?_⟩
      intro x j h hj _
      rw [encode,growing]
      exact Nat.mul_le_mul_right 2 hj.le
    · intro Y s v a i f H _ _ W
      exact record_serves H.fit (H.get width) (A.pull H) (B.pull H) i W
  have S := V19ResponderProofLoop.serves model

  constructor
  · intro Y s v a h H R lt
    have len : ∀ y, (h y).length < n (a y)*6 := by
      intro y
      have e := lt y
      rw [ticks_eq] at e
      omega
    apply (S.command a h H R len).output
    intro y
    let i := (h y).length/6
    have hi : i < n (a y) := by have := len y; unfold i; omega
    have lo : i*6 ≤ (h y).length := by unfold i; omega
    have e : (h y).length < (i+1)*6 := by unfold i; omega
    simp only [inside _ _ _ hi lo e, replay_at _ _ _ _ _ hi lo e]
  · intro Y s v a h H R eq
    have len : ∀ y, (h y).length = n (a y)*6 := by
      intro y
      have e := eq y
      rw [ticks_eq] at e
      omega
    apply (S.output a h H R len).output
    intro y
    rw [playback,V19ResponderProofLoop.done _ _ _ _ _ (len y)]

end
end OwfCommit.V19GaugeProof.Alternate
