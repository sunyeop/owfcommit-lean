import OwfCommit.Recording.GuessCircuit.Frame
import OwfCommit.Recording.GuessCircuit.Domain

/-! Generate optional continuations only at the outputs of complete preceding histories. -/
namespace OwfCommit.GuessCircuitLink

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmBit WordAlgorithmSub
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open SenderMachine (Program width)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule
open ResponseSamplerOption (encode)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerCompose (fixed transform)
open WordAlgorithmScan (project wrap)
open WordAlgorithmTrace (record)
open SenderMachine (interpreter memory)
open GuessCircuitPrefix (Place step span)
open SenderCircuitPlan (send)
open private OwfCommit.ContinuationTrial.destination from OwfCommit.Binding.ContinuationTrial
open GateArithmeticPacket (cat)
open GuessCircuitFrame (place placeData format parse unpack report reportData sent)
open MeasuredProgramPlan (Plan)
open ResponseSamplerCompose (thenDo)
open ResponseSamplerLocal (bind)

open GuessCircuitDomain (Lands)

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
  apply ResponseSamplerOption.serves (o := fun y => (P (p y)).output (h y))
    (e := fun _ => a) H.fit R
  · intro Z q w i o B eq C
    have D := Y _ o (H.trans B) C (fun z => ⟨h (i z),L (i z),eq z⟩)
    exact ResponseSamplerOption.replace D
      (fun z => congrArg (Q (p (i z))) (eq z)) (fun _ => rfl)
  · intro Z q w i B eq
    exact ResponseSamplerOption.replace (N.pull (H.trans B))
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
end OwfCommit.GuessCircuitLink
