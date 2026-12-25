import V19ResponderProofData

/-! Classical generation for successive plans reuses the first result and the remaining history. -/
namespace OwfCommit.V19ResponderProofCompose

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
open V19ResponderProofLocal (bind constant map)
open V19RoutineProofSequence (serial)

variable {X : Type} {r d k t m : X → ℕ} {u : X → Word} {α β : X → Type}
    {P : ∀ x, Plan (α x) (d x) (k x)}
    {a : ∀ x, α x → Word} {b : ∀ x, β x → Word}

theorem idle (fit : Fits r u) : Commands r u (fun _ => []) := by
  exact literal fit _

theorem fixed {v : ∀ x, α x} (S : Computes r u (fun x => a x (v x))) :
    Serves (d := d) (k := k) r u (fun x => constant (v x)) t a where
  command _ _ h _ _ := idle h.fit
  output _ _ h _ _ := h.get S

theorem transform (f : ∀ x, α x → β x) (A : Serves r u P t a)
    (B : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X) (y : ∀ i, α (p i)),
      Access r u s v p → Computes s v (fun i => a (p i) (y i)) →
        Computes s v (fun i => b (p i) (f (p i) (y i)))) :
    Serves r u (fun x => map (P x) (f x)) t b where
  command := A.command
  output p h H Y eq := B p (fun i => (P (p i)).output (h i)) H (A.output p h H Y eq)

theorem thenDo (Q : ∀ x, α x → Plan (β x) (d x) (k x)) (A : Serves r u P t a)
    (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (B : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (h : ∀ y, List (Bits (k (p y)))), Access r u s v p → Slots s v h →
      (∀ y, (h y).length = t (p y)) →
      Computes s v (fun y => a (p y) ((P (p y)).output (h y))) →
      Serves s v (fun i => Q (p i) ((P (p i)).output (h i))) (fun i => m (p i))
        (fun i => b (p i))) :
    Serves r u (fun x => bind (P x) (t x) (Q x)) (fun x => t x + m x) b where
  command := by
    intro Y s v p h H Yh lt
    apply branch H.fit (natLt H.fit Yh.count (H.get T))
    · let f := fun i : {y // (h y).length < t (p y)} => i.val
      apply (A.command _ _ (H.restrict f) (Yh.restrict f) (fun i => i.property)).output
      intro i
      simp only [V19ResponderProofLocal.bind,f,ite_eq_left i.property]
    · let f := fun i : {y // ¬ (h y).length < t (p y)} => i.val
      let G := H.restrict f
      have le := fun i => Nat.le_of_not_lt (show ¬ (h (f i)).length < t (p (f i)) from i.property)
      obtain ⟨L,R⟩ := (Yh.restrict f).split G.fit (G.get K) (G.get T) le
      have eq (i) : ((h (f i)).take (t (p (f i)))).length = t (p (f i)) := by
        rw [List.length_take,min_eq_left (le i)]
      have C := B _ _ G L eq (A.output _ _ G L eq)
      have e (i) : ((h (f i)).drop (t (p (f i)))).length < m (p (f i)) := by
        rw [List.length_drop]
        have h₁ := lt (f i)
        have h₂ := le i
        omega
      apply (C.command id _ (Access.same G.fit) R e).output
      intro i
      simp only [V19ResponderProofLocal.bind,f,id_eq,ite_eq_right i.property]
  output := by
    intro Y s v p h H Yh len
    have le (i) : t (p i) ≤ (h i).length := by rw [len]; omega
    obtain ⟨L,R⟩ := Yh.split H.fit (H.get K) (H.get T) le
    have eq (i) : ((h i).take (t (p i))).length = t (p i) := by
      rw [List.length_take,min_eq_left (le i)]
    have C := B _ _ H L eq (A.output _ _ H L eq)
    have e (i) : ((h i).drop (t (p i))).length = m (p i) := by
      rw [List.length_drop,len,Nat.add_sub_cancel_left]
    exact C.output id _ (Access.same H.fit) R e

end
end OwfCommit.V19ResponderProofCompose

