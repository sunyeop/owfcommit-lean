import V19TargetProofPairing
import V19FreshProofRead

/-! A recorder cycle exposes only its measured candidate. The classical controller passes the internal estimate to the repair routine. -/
namespace OwfCommit.V19TargetProofFreshCycle

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable
open V19HonestProofBits (width)
open V19TargetProofSchedule (Num BitCode)
open V19RecordProofCodec (cell)
open V19FairTapeMachine (append append_cells)
open V19FlowProofSpec (record)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (transform thenDo)
open V19ResponderProofLocal (bind constant)
open V19FreshProofPlan (steps stopped pick)
open V19GaugeProof (Run)
open V19FreshProofRead (singleCycle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r b d k l z : X → ℕ} {u : X → Word}
    {E : X → Type} {enc : ∀ x, E x → Word}
    (L : ∀ x, Run (E x) (d x) (k x) (l x))
    (R : ∀ x, E x → Run (Option (Bits (b x))) (d x) (k x) (z x))

def Available (r : X → ℕ) (u : X → Word) (enc : ∀ x, E x → Word) : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (y : ∀ i, E (a i)),
    Access r u s v a → Computes s v (fun i => enc (a i) (y i)) →
      Serves s v (fun i => (R (a i) (y i)).plan) (fun i => z (a i))
        (fun _ t => List.ofFn (cell t))

theorem serves (K : Num r u k) (T : Num r u l)
    (S : Serves r u (fun x => (L x).plan) l enc) (A : Available R r u enc) :
    Serves r u (fun x => (singleCycle (L x) (R x)).plan)
      (fun x => l x + z x) (fun _ t => List.ofFn (cell t.2)) := by
  apply thenDo (fun x y => V19ResponderProofLocal.map (R x y).plan (fun t => (y,t))) S K T
  intro Y s v a h G _ _ data
  let y := fun i => (L (a i)).plan.output (h i)
  apply transform (fun i t => (y i,t)) (A a y G data)
  intro Z q w p t H codes
  exact codes

end
end OwfCommit.V19TargetProofFreshCycle
