import V19ResponderProofCompose

/-! Partially read histories expose no terminal report and completed histories issue no further commands. -/
namespace OwfCommit.V19ResponderProofSeal

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open V19ResponderProofData
open V19FlowProofPlan (eval probability)
open V19FlowProofSpec (record Specification)
open V19ResponderProofCompose (idle)
open ClassicalInteraction

section
variable {d k v : ℕ} (P : Plan (Option (Bits v)) d k) (t : ℕ)

def closedPlan : Plan (Option (Bits v)) d k where
  word h := if h.length < t then P.word h else none
  output h := if h.length = t then P.output h else none

theorem bounded (H : Bounded P t) : Bounded (closedPlan P t) t := by
  intro h lt W eq
  exact H h lt W (by simpa only [closedPlan,ite_eq_left lt] using eq)

theorem law (s : ℕ) (h : List (Bits k)) (len : h.length + s = t)
    (E : Option (Bits v) → Operator d) : eval (closedPlan P t) s h E = eval P s h E := by
  induction s generalizing h with
  | zero => simp [eval,closedPlan,show h.length = t by omega]
  | succ s ih =>
    have atWord : (closedPlan P t).word h = P.word h := by
      simp only [closedPlan,ite_eq_left (by omega : h.length < t)]
    have step (z : Bits k) := ih (h ++ [z]) (by simp; omega)
    rw [eval,eval,atWord]
    cases P.word h <;> simp only [step]

theorem mass (x : Option (Bits v)) (i : Fin d) :
    probability (closedPlan P t) t x i = probability P t x i := by
  rw [V19FlowProofPlan.probability,V19FlowProofPlan.probability,law P t t [] (by simp)]

end

variable {X : Type} {r p d k c t v : X → ℕ} {u : X → Word}

theorem failure (fit : Fits r u) (V : Computes r u (digits v)) :
    Computes r u (fun x => record (n := v x) none) := by
  apply (cat fit (literal fit [false]) (uniformBits fit V false)).output
  intro x
  simp [record,List.ofFn_const]

theorem total {P : ∀ x, Plan (Option (Bits (v x))) (d x) (k x)}
    {h : ∀ x, List (Bits (k x))} (fit : Fits r u)
    (V : Computes r u (digits v)) (T : Computes r u (digits t)) (H : Slots r u h)
    (len : ∀ x, (h x).length ≤ t x)
    (run : Serves r u P t (fun _ => record)) :
    Commands r u (fun x => gatesOf ((closedPlan (P x) (t x)).word (h x))) ∧
    Computes r u (fun x => record ((closedPlan (P x) (t x)).output (h x))) := by
  have test := natLt fit H.count T
  let left := fun i : {x // (h x).length < t x} => i.val
  let right := fun i : {x // ¬ (h x).length < t x} => i.val
  have eq (i) : (h (right i)).length = t (right i) :=
    Nat.le_antisymm (len _) (Nat.le_of_not_lt i.property)
  constructor
  · apply branch fit test
    · apply (run.command left _ ((Access.same fit).restrict left) (H.restrict left)
        (fun i => i.property)).output
      intro i
      simp only [closedPlan,left,ite_eq_left i.property]
    · apply (idle (fit.restrict right)).output
      intro i
      simp only [closedPlan,ite_eq_right i.property]
      rfl
  · apply branch fit test
    · apply (failure (fit.restrict left) (V.restrict left)).output
      intro i
      simp only [closedPlan,left,ite_eq_right (Nat.ne_of_lt i.property)]
    · apply (run.output right _ ((Access.same fit).restrict right) (H.restrict right) eq).output
      intro i
      have e : (h i.val).length = t i.val := eq i
      simp only [closedPlan,right,ite_eq_left e]

theorem spec {P : V19FlowProofSpec.Family p k c v}
    (fit : Fits r u) (R : Computes r u (digits r)) (D : Computes r u (digits p))
    (K : Computes r u (digits k)) (T : Computes r u (digits t)) (C : Computes r u (digits c))
    (V : Computes r u (digits v)) (B : ∀ x b, Bounded (P x b) (t x))
    (run : ∀ {Y : Type} {s : Y → ℕ} {z : Y → Word} (a : Y → X)
      (coin : ∀ i, Bits (c (a i))), Access r u s z a →
      Computes s z (fun i => List.ofFn (coin i)) →
      Serves s z (fun i => P (a i) (coin i)) (fun i => t (a i)) (fun _ => record)) :
    Specification r u t (fun x b => closedPlan (P x b) (t x)) where
  input := fit
  scale := R
  memory := D
  width := K
  count := T
  random := C
  output := V
  bounds x b := bounded _ _ (B x b)
  uniform := by
    intro Y s z a b h H S U Z A L lim
    have G : Access r u s z a := ⟨H,size H S,U⟩
    exact total (h := h) H (G.get V) (G.get T) ⟨A,L⟩ lim (run a b G Z)


end
end OwfCommit.V19ResponderProofSeal
