import V19ResponderProofRows
import V19ResponderProofCell
import V19SourceDeviceProofOutcome
import V19ClosingProofGuard

/-! Uniform presentation of a retained opening as source coordinates or an empty result. -/
namespace OwfCommit.V19ResponderProofView

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofPair V19RoutineProofBit V19RoutineProofSub V19RoutineProofCompare
open V19RoutineProofRelease (literal)
open V19HonestProofBits (both neg)
open V19RoutineProofPredicate
open V19RoutineProofHistory (History tailPart)
open V19RoutineProofGather (same)
open V19HonestProofCases (Some Bit defaultCase andThen)
open V19HonestProofHeaders (Widths)
open V19HonestProofSlots (slot)
open V19HonestProofPacket (masked masked_data)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule


open V19TargetProofSchedule (Num)
open V19PadProofNormalize (Secure)
open V19EndProofModel (Position sender protocol)
open V19UniformSender (Program)
open V19SourceDeviceProof (Second)
open V19FlowProofSpec (record)
open V19UnlistedOpening (publicWord)
open V19HonestProofRecorded (tail)
open V19SecondReadout (Row)
open V19ResponderProofOption (byFlag)
open V19CircuitProofPacket (cat)
open NativeTrialCoupling (castWord)
open V19HeavySourceContinuation (reflectedTree)
open V19HeavyFreshTrial (Opened encode)
open V19ResponderProofRows (rows)
open V19ResponderProofCell (entry)
open V19ProtectedMiss (sitesAt)
open V19SampledWitness (Report)
open V19FiniteGateSet (basis)
open V19ResponderProofLabel (Seed read code)
open V19SourceDeviceProof (outcome)

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

def Empty (I : Index F) (f : FunctionFamily d) (n : ℕ) (v : Opened I f n) :=
  v = none ∨ v = some (fun _ => none)

/-- A complete tree supplies a row at each source. A failed decode leaves
no row available at any site. -/
def View (I : Index F) (f : FunctionFamily d) (r : X → ℕ) (u : X → Word)
    (n : X → ℕ) (v : ∀ x, Opened I f (n x)) : Prop :=
  ∀ (z : X → Word),
    (∀ {Y : Type} (a : Y → X) (t : Y → Transcript)
      (l : ∀ y, (t y).length = sitesAt I f (n (a y))),
      (∀ y, v (a y) = some (entry (n (a y)) (sitesAt I f (n (a y))) (t y) (l y))) →
      History (fun y => r (a y)) (fun y => u (a y)) t →
      Computes (fun y => r (a y)) (fun y => u (a y)) (fun y => z (a y))) →
    (∀ {Y : Type} (a : Y → X), (∀ y, v (a y) = some (fun _ => none)) →
      Computes (fun y => r (a y)) (fun y => u (a y)) (fun y => z (a y))) →
    (∀ {Y : Type} (a : Y → X), (∀ y, v (a y) = none) →
      Computes (fun y => r (a y)) (fun y => u (a y)) (fun y => z (a y))) →
    Computes r u z

theorem empty_read {m b w : ℕ} {v : Opened I f m} (bad : Empty I f m v)
    (z : Fin w) (g : Seed (d m) b) :
    read I f m b z g (some v) = none := by
  rcases bad with rfl | rfl
  · unfold V19ResponderProofLabel.read
    split <;> rfl
  · unfold V19ResponderProofLabel.read
    split
    · rename_i real
      have miss : V19HeavyValidOpenings.accepted I f m (some (fun _ => none)) = false := by
        apply decide_eq_false
        intro h
        exact Bool.false_ne_true (h ⟨z.val,real⟩)
      simp only [Option.bind_some,id_eq,miss,Bool.false_eq_true,ite_false]
    · rfl

variable {v : ∀ x, Opened I f (n x)}

theorem failed (miss : ∀ x, v x = none) : View I f r u n v :=
  fun _ _ _ no => no id miss

theorem missing (miss : ∀ x, v x = some (fun _ => none)) : View I f r u n v :=
  fun _ _ empty _ => empty id miss

theorem parsed (t : X → Transcript) (len : ∀ x, (t x).length = sitesAt I f (n x))
    (eq : ∀ x, v x = some (entry (n x) (sitesAt I f (n x)) (t x) (len x)))
    (T : History r u t) : View I f r u n v :=
  fun _ yes _ _ => yes id t len eq T

theorem casesOn {α : X → Type} {o : ∀ x, Option (α x)} (input : Fits r u)
    (T : Computes r u (fun x => [(o x).isSome]))
    (yes : ∀ {Y : Type} (a : Y → X) (m : ∀ y, α (a y)), (∀ y, o (a y) = some (m y)) →
      View I f (fun y => r (a y)) (fun y => u (a y)) (fun y => n (a y)) (fun y => v (a y)))
    (no : ∀ {Y : Type} (a : Y → X), (∀ y, o (a y) = none) →
      View I f (fun y => r (a y)) (fun y => u (a y)) (fun y => n (a y)) (fun y => v (a y))) :
    View I f r u n v := by
  intro z read missing failed
  apply byFlag input T
  · intro Y a m e
    exact yes a m e (fun y => z (a y)) (fun b => read (a ∘ b))
      (fun b => missing (a ∘ b)) (fun b => failed (a ∘ b))
  · intro Y a e
    exact no a e (fun y => z (a y)) (fun b => read (a ∘ b))
      (fun b => missing (a ∘ b)) (fun b => failed (a ∘ b))

end
end OwfCommit.V19ResponderProofView

