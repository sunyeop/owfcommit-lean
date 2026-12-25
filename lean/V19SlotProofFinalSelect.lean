import V19GaugeProofServes
import V19FlowProofSpec
import V19ResponderProofOption

/-! Select between finite controllers with the same bound at a
computed Boolean condition. -/
namespace OwfCommit.V19SlotProofFinalSelect

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofChoose
open V19RoutineProofBit (uniformBits)
open V19CircuitProofPacket (cat)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofOption (servesFlag)
open V19FlowProofSpec (record)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r d k t n : X → ℕ} {u : X → Word}
  {Y : X → Type} {enc : ∀ x, Y x → Word}
  {P Q : ∀ x, Plan (Y x) (d x) (k x)}

theorem choose {b : X → Bool} (flag : Computes r u (fun x => [b x]))
    (A : Serves r u P t enc) (B : Serves r u Q t enc) :
    Serves r u (fun x => if b x then P x else Q x) t enc := by
  let o : X → Option Unit := fun x => if b x then some () else none
  have seen : Computes r u (fun x => [(o x).isSome]) := by
    apply flag.output
    intro x
    cases h : b x <;> simp [o,h]
  apply servesFlag (o := o) seen
  · intro Y s v a f H E
    refine V19ResponderProofOption.replace (A.pull H) ?_ (fun _ => rfl)
    intro y
    have yes : b (a y) = true := by
      have h := E y
      cases eq : b (a y) <;> simp [o,eq] at h ⊢
    simp [yes]
  · intro Y s v a H E
    refine V19ResponderProofOption.replace (B.pull H) ?_ (fun _ => rfl)
    intro y
    have no : b (a y) = false := by
      have h := E y
      cases eq : b (a y) <;> simp [o,eq] at h ⊢
    simp [no]

def encoded {w : ℕ} (o : Bool × Option (Bits w)) : Word := o.1 :: record o.2

theorem noneCode (fit : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => record (none : Option (Bits (n x)))) := by
  apply (cat fit (literal fit [false]) (uniformBits fit N false)).output
  intro x
  simp [record,List.ofFn_const]

theorem emptyCode (fit : Fits r u) (N : Computes r u (digits n)) (b : Bool) :
    Computes r u (fun x => encoded ((b,none) : Bool × Option (Bits (n x)))) :=
  cat fit (literal fit [b]) (noneCode fit N)

end
end OwfCommit.V19SlotProofFinalSelect
