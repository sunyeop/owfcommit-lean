import V19ResponderProofReport
import V19ResponderProofWord
import V19ClosingProofObserver
import V19ResponderProofSelected

/-! Uniform postprocessing of the measured terminal coordinate, including all abort branches. -/
namespace OwfCommit.V19ResponderProofOutcome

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
open V19ResponderProofView (View)
open V19ResponderProofWord (publicCode wire)
open V19ResponderProofReport (report)
open V19ResponderProofSegments (payload present)
open V19UniformSender (width)
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : Secure f) (C : Code I) (W : WidthCode d) (H : Program)

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    (p : ∀ x, Position I f H (n x)) (D : ∀ x, Second I f H (n x) (i x) (p x))
    (positive : ∀ x, 1 ≤ n x)
    (normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)
    {z : ∀ x, Option (Bits (width H (n x)+1))}
    (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))
    (CTRL : Computes r u (fun x => (p x).control))
    (Z : Computes r u (fun x => record (z x)))

def packet {m : ℕ} (p : Position I f H m) (z : Bits (width H m+1)) (w : Bits (F.width m)) :
    Report (sender I f H m) (F.width m) :=
  ⟨p.transcript,p.control,z 0,basis _ (Fin.tail z),w⟩

include hf C W D input N J T CTRL in
theorem aligned (v : ∀ x, Bits (width H (n x)+1)) (w : ∀ x, Bits (F.width (n x)))
    (V : Computes r u (fun x => List.ofFn (v x))) :
    View I f r u n (fun x => encode I f (n x) (i x) (normal x)
      (some (packet H (p x) (v x) (w x)))) := by
  have tail : Computes r u (fun x => List.ofFn
      ((basis (width H (n x))).symm (basis _ (Fin.tail (v x))))) := by
    apply (drop input V (number input 1)).output
    intro x
    simp [List.ofFn_succ]
    funext i
    rfl
  have obs := (V19ClosingProof.observe (protocol I f) H (j := fun x => basis _ (Fin.tail (v x)))
    input N T CTRL tail).2
  have cal := V19HonestProofPrograms.build f C W input N
  have sl := slot hf C W (j := i) input N
    (fun x => (V19Grid.normal_iff I.wire f _).mp (normal x)) J
  have tr := wire C W H p D input N J T
  exact report D (fun x => packet H (p x) (v x) (w x)) normal
    (fun x => (D x).transcript_eq (0 : Fin (V19UniformSender.memory H (n x))))
    input J tr sl cal.count obs

include hf C W input N J T CTRL Z in
theorem view : View I f r u n (fun x =>
    outcome H (p x) (D x) (normal x) (positive x) (z x)) := by
  have U := publicCode hf C W H p D positive input N J T
  apply V19ResponderProofView.casesOn input (present input Z)
  · intro Y a v ez
    have fit := input.restrict a
    have V := payload fit (Z.restrict a) ez
    apply V19ResponderProofView.casesOn fit (present fit (U.restrict a))
    · intro K b w ew
      let l := a ∘ b
      have eq (y : K) :
          outcome H (p (l y)) (D (l y)) (normal (l y)) (positive (l y)) (z (l y)) =
          encode I f (n (l y)) (i (l y)) (normal (l y))
            (some (packet H (p (l y)) (v (b y)) (w y))) := by
        dsimp only [l,Function.comp_apply]
        rw [outcome,ez (b y),Option.bind_some,ew y]
        rfl
      have yes := aligned hf C W H (fun y => p (l y)) (fun y => D (l y))
        (fun y => normal (l y)) (input.restrict l) (N.restrict l) (J.restrict l)
        (T.restrict l) (CTRL.restrict l) (fun y => v (b y)) w (V.restrict b)
      exact (funext eq).symm ▸ yes
    · intro K b ew
      apply V19ResponderProofView.failed
      intro y
      simp only [outcome,ez (b y),Option.bind_some,ew y,Option.map_none,encode]
  · intro Y a e
    apply V19ResponderProofView.failed
    intro y
    simp only [outcome,e y,Option.bind_none,encode,Option.map_none]

variable {b padded : X → ℕ} {j : ∀ x, Fin (padded x)} {g : ∀ x, Seed (d (n x)) (b x)}

include hf C W input N J T CTRL Z in
theorem uniform (B : Num r u b) (SLOT : Num r u (fun x => (j x).val))
    (G : Computes r u (fun x => List.ofFn ((basis _).symm (g x)))) :
    Computes r u (fun x => List.ofFn (code (n x) (b x) (read I f (n x) (b x) (j x) (g x)
      (some (outcome H (p x) (D x) (normal x) (positive x) (z x)))))) := by
  apply view hf C W H p D positive normal input N J T CTRL Z
  · intro Y a t l eq T'
    exact V19ResponderProofSelected.selected (I := I) (f := f) (t := t)
      (z := fun y => j (a y)) (g := fun y => g (a y))
      (v := fun y => outcome H (p (a y)) (D (a y)) (normal (a y)) (positive (a y)) (z (a y)))
      l eq hf W (input.restrict a) (N.restrict a) (B.restrict a) T' (SLOT.restrict a) (G.restrict a)
  · intro Y a bad
    apply (V19ResponderProofFingerprint.no (input.restrict a) (N.restrict a) (B.restrict a)).output
    intro y
    exact congrArg (fun l => List.ofFn (code (n (a y)) (b (a y)) l))
      (V19ResponderProofView.empty_read (I := I) (f := f) (m := n (a y))
        (Or.inr (bad y)) (j (a y)) (g (a y))).symm
  · intro Y a bad
    apply (V19ResponderProofFingerprint.no (input.restrict a) (N.restrict a) (B.restrict a)).output
    intro y
    exact congrArg (fun l => List.ofFn (code (n (a y)) (b (a y)) l))
      (V19ResponderProofView.empty_read (I := I) (f := f) (m := n (a y))
        (Or.inl (bad y)) (j (a y)) (g (a y))).symm

end
end OwfCommit.V19ResponderProofOutcome

