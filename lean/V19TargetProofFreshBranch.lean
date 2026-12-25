import V19TargetProofFreshOutput
import V19TargetProofFreshClock
import V19ResponderProofOption

/-! A stopped branch fills its remaining time with idle gates and returns the completed prefix of its chronological recorder. -/
namespace OwfCommit.V19TargetProofFreshBranch

open V19StackProofCode V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofRelease
open V19TargetProofSchedule (Num)
open V19RecordProofCodec (cell)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves)
open V19ResponderProofCompose (transform thenDo)
open V19ResponderProofLocal (constant)
open V19FreshProofPlan (steps pick)
open V19GaugeProof (Run)
open V19FreshProofRead (singleCycle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open V19TargetProofFreshOutput (encoded)
open RecorderInstrument (StoppedOutcome)
open V19ResponderProofCompose (fixed)

def save {b W : ℕ} {E : Type} (z : StoppedOutcome Unit E (Bits b) W) : Word :=
  encoded W z.2.2.1

variable {X : Type} {r k d c l W b : X → ℕ} {u : X → Word}
    {E : X → Type} {el : ∀ x, E x → Word}
    {C : ∀ x, Plan (E x × Option (Bits (b x))) (d x) (k x)}
    {L : ∀ x, Plan (E x) (d x) (k x)}
    {j : ∀ x, Fin (W x)}

theorem stops (K : Num r u k) (T : Num r u c)
    (J : Num r u (fun x => (j x).val)) (B : Num r u b) (M : Num r u W)
    (S : Serves r u C c (fun _ t => List.ofFn (cell t.2)))
    (F : Serves r u L l el) :
    Serves r u (fun x => steps (C x) (c x) (L x) (j x).val)
      (fun x => (j x).val*c x + l x) (fun x z => encoded (W x) z.1) where
  command a h G D bound :=
    V19TargetProofFreshClock.issue G.fit (G.get K) (G.get T) (G.get J)
      (S.pull G) (F.pull G) D bound
  output a h G D full :=
    V19TargetProofFreshOutput.output (fun y => L (a y)) G.fit
      (G.get K) (G.get T) (G.get J) (G.get B) (G.get M) (S.pull G) D
      (fun y => by rw [full]; exact Nat.le_add_right _ _) (fun y => (j (a y)).isLt.le)

theorem serves (H : Fits r u) (K : Num r u k) (T : Num r u c) (Z : Num r u l)
    (J : Num r u (fun x => (j x).val)) (B : Num r u b) (M : Num r u W)
    (S : Serves r u C c (fun _ t => List.ofFn (cell t.2)))
    (F : Serves r u L l el) :
    Serves r u (fun x => V19FreshProofPlan.branch (C x) (c x) (L x) (l x) (j x))
      (fun x => W x*c x + l x) (fun _ => save) := by
  let a := fun x => (j x).val*c x + l x
  let m := fun x => W x*c x + l x
  have eq (x) : m x = a x + (m x - a x) :=
    (Nat.add_sub_of_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ (j x).isLt.le) _)).symm
  apply V19ResponderProofOption.replace _ (fun _ => rfl) eq
  apply thenDo (m := fun x => m x - a x)
    (fun x z => constant (d := d x) (k := k x)
      (⟨(),j x,z⟩ : StoppedOutcome Unit (E x) (Bits (b x)) (W x)))
    (stops (j := j) K T J B M S F) K (plus H (times H J T) Z)
  intro Y s v p h G D full data
  exact fixed data

end
end OwfCommit.V19TargetProofFreshBranch
