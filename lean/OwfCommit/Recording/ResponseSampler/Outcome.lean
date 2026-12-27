import OwfCommit.Recording.ResponseSampler.Report
import OwfCommit.Recording.ResponseSampler.Word
import OwfCommit.Extraction.QueryReadout.Observer
import OwfCommit.Recording.ResponseSampler.Selected

/-! Uniform postprocessing of the measured terminal coordinate, including all abort branches. -/
namespace OwfCommit.ResponseSamplerOutcome

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmPair WordAlgorithmBit WordAlgorithmSub WordAlgorithmCompare
open WordAlgorithmRelease (literal)
open HonestImplementationBits (both neg)
open WordAlgorithmPredicate
open WordAlgorithmHistory (History tailPart)
open WordAlgorithmGather (same)
open HonestImplementationCases (Some Bit defaultCase andThen)
open HonestImplementationHeaders (Widths)
open HonestImplementationSlots (slot)
open HonestImplementationPacket (masked masked_data)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] ProtocolGrid.schedule


open TargetReductionSchedule (Num)
open LengthNormalization (Secure)
open SenderMemoryModel (Position sender protocol)
open SenderMachine (Program)
open SourceCircuit (Second)
open MeasuredProgramSpec (record)
open UnlistedOpening (publicWord)
open HonestImplementationRecorded (tail)
open SecondReadout (Row)
open ResponseSamplerOption (byFlag)
open GateArithmeticPacket (cat)
open NativeTrialCoupling (castWord)
open HeavySourceContinuation (reflectedTree)
open HeavyFreshTrial (Opened encode)
open ResponseSamplerRows (rows)
open ResponseSamplerCell (entry)
open ProtectedMiss (sitesAt)
open SampledWitness (Report)
open FiniteGateSet (basis)
open ResponseSamplerLabel (Seed read code)
open SourceCircuit (outcome)
open ResponseSamplerView (View)
open ResponseSamplerWord (publicCode wire)
open ResponseSamplerReport (report)
open ResponseSamplerSegments (payload present)
open SenderMachine (width)
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : Secure f) (C : Code I) (W : WidthCode d) (H : Program)

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    (p : ∀ x, Position I f H (n x)) (D : ∀ x, Second I f H (n x) (i x) (p x))
    (positive : ∀ x, 1 ≤ n x)
    (normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true)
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
  have obs := (QueryReadout.observe (protocol I f) H (j := fun x => basis _ (Fin.tail (v x)))
    input N T CTRL tail).2
  have cal := HonestImplementationPrograms.build f C W input N
  have sl := slot hf C W (j := i) input N
    (fun x => (ProtocolGrid.normal_iff I.wire f _).mp (normal x)) J
  have tr := wire C W H p D input N J T
  exact report D (fun x => packet H (p x) (v x) (w x)) normal
    (fun x => (D x).transcript_eq (0 : Fin (SenderMachine.memory H (n x))))
    input J tr sl cal.count obs

include hf C W input N J T CTRL Z in
theorem view : View I f r u n (fun x =>
    outcome H (p x) (D x) (normal x) (positive x) (z x)) := by
  have U := publicCode hf C W H p D positive input N J T
  apply ResponseSamplerView.casesOn input (present input Z)
  · intro Y a v ez
    have fit := input.restrict a
    have V := payload fit (Z.restrict a) ez
    apply ResponseSamplerView.casesOn fit (present fit (U.restrict a))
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
      apply ResponseSamplerView.failed
      intro y
      simp only [outcome,ez (b y),Option.bind_some,ew y,Option.map_none,encode]
  · intro Y a e
    apply ResponseSamplerView.failed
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
    exact ResponseSamplerSelected.selected (I := I) (f := f) (t := t)
      (z := fun y => j (a y)) (g := fun y => g (a y))
      (v := fun y => outcome H (p (a y)) (D (a y)) (normal (a y)) (positive (a y)) (z (a y)))
      l eq hf W (input.restrict a) (N.restrict a) (B.restrict a) T' (SLOT.restrict a) (G.restrict a)
  · intro Y a bad
    apply (ResponseSamplerFingerprint.no (input.restrict a) (N.restrict a) (B.restrict a)).output
    intro y
    exact congrArg (fun l => List.ofFn (code (n (a y)) (b (a y)) l))
      (ResponseSamplerView.empty_read (I := I) (f := f) (m := n (a y))
        (Or.inr (bad y)) (j (a y)) (g (a y))).symm
  · intro Y a bad
    apply (ResponseSamplerFingerprint.no (input.restrict a) (N.restrict a) (B.restrict a)).output
    intro y
    exact congrArg (fun l => List.ofFn (code (n (a y)) (b (a y)) l))
      (ResponseSamplerView.empty_read (I := I) (f := f) (m := n (a y))
        (Or.inl (bad y)) (j (a y)) (g (a y))).symm

end
end OwfCommit.ResponseSamplerOutcome
