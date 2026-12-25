import V19GuessProofFrame
import V19GuessProofDomain

/-! Generate optional continuations only at the outputs of complete preceding histories. -/
namespace OwfCommit.V19GuessProofLink

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofSub
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width)
open V19FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open V19ResponderProofOption (encode)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (fixed transform)
open V19RoutineProofScan (project wrap)
open V19RoutineProofTrace (record)
open V19UniformSender (interpreter memory)
open V19GuessProofPrefix (Place step span)
open V19SendProofPlan (send)
open private OwfCommit.V19NativeTrial.destination from V19NativeTrial
open V19CircuitProofPacket (cat)
open V19GuessProofFrame (place placeData format parse unpack report reportData sent)
open V19FlowProofPlan (Plan)
open V19ResponderProofCompose (thenDo)
open V19ResponderProofLocal (bind)

open V19GuessProofDomain (Lands)

variable {X : Type} {r d k t m : X → ℕ} {u : X → Word} {α : Type}
    {a : α → Word} {P : ∀ x, Plan (Option α) (d x) (k x)}

theorem link (Q : ∀ x, Option α → Plan Bool (d x) (k x))
    (A : Serves r u P t (fun _ => encode a))
    (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (N : Serves r u (fun x => Q x none) m (fun _ b => [b]))
    (Y : ∀ {Z : Type} {s : Z → ℕ} {v : Z → Word} (p : Z → X) (o : Z → α),
      Access r u s v p → Computes s v (fun z => a (o z)) →
      (∀ z, Lands (P (p z)) (t (p z)) (some (o z))) →
      Serves s v (fun z => Q (p z) (some (o z))) (fun z => m (p z)) (fun _ b => [b])) :
    Serves r u (fun x => bind (P x) (t x) (Q x)) (fun x => t x + m x) (fun _ b => [b]) := by
  apply thenDo Q A K T
  intro U s v p h H _ L R
  apply V19ResponderProofOption.serves (o := fun y => (P (p y)).output (h y))
    (e := fun _ => a) H.fit R
  · intro Z q w i o B eq C
    have D := Y _ o (H.trans B) C (fun z => ⟨h (i z),L (i z),eq z⟩)
    exact V19ResponderProofOption.replace D
      (fun z => congrArg (Q (p (i z))) (eq z)) (fun _ => rfl)
  · intro Z q w i B eq
    exact V19ResponderProofOption.replace (N.pull (H.trans B))
      (fun z => congrArg (Q (p (i z))) (eq z)) (fun _ => rfl)

theorem peel {c : X → ℕ} {z : ∀ x, Bits (c x+1)} (input : Fits r u)
    (Z : Computes r u (fun x => List.ofFn (z x))) :
    Bit r u (fun x => z x 0) ∧ Computes r u (fun x => List.ofFn (Fin.tail (z x))) := by
  constructor
  · apply (take input Z (number input 1)).output
    intro x
    rw [List.ofFn_succ]
    rfl
  · apply (drop input Z (number input 1)).output
    intro x
    rw [List.ofFn_succ]
    rfl

end
end OwfCommit.V19GuessProofLink
