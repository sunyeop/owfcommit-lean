import OwfCommit.Recording.ResponseSampler.View
import OwfCommit.Recording.ResponseSampler.Contents
import OwfCommit.Recording.ResponseSampler.Projection
import OwfCommit.Recording.ResponseSampler.Segments

/-! Compute the retained source rows from the sender's measured witness. -/
namespace OwfCommit.ResponseSamplerReport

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
open HonestImplementationSetup (Ready)
open ResponseSamplerContents (contents)
open ResponseSamplerProjection (decoded absent)
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {X : Type} {r n : X → ℕ} {u w : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {R : PublicStop.Rule}

local notation "sched" => ProtocolGrid.schedule I.wire f
local notation "M" => (sched).copies

variable {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {test : X → OpeningTest}
    (D : ∀ x, Row (ProtocolGrid.schedule I.wire f) R (n x) (i x) (test x))
    {C : X → Circuit} (q : ∀ x, Report (C x) (F.width (n x)))
    (h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true)
    (eq : ∀ x, (q x).transcript = (D x).transcript)
    (input : Fits r u) (J : Num r u (fun x => (i x).val))
    (T : History r u (fun x => (D x).wire))
    (G : Ready r u (fun x => (ProtocolGrid.schedule I.wire f).setup (n x)) (fun x =>
      Row.code (A := ProtocolGrid.schedule I.wire f) (n := n x) (i := i x)))

local notation "sample" => fun x => (C x).witness (q x).transcript (q x).control (q x).basis
local notation "book" => fun x : X => Row.code (A := ProtocolGrid.schedule I.wire f) (n := n x) (i := i x)
include eq input T G in
theorem localWord (W : Computes r u w)
    (localRead : ∀ x, (M).copyWitness (n x) ((sample) x) (i x) = some (w x)) :
    View I f r u n (fun x => encode I f (n x) (i x) (h x) (some (q x))) := by
  have existsChecked (x : X) {c} (ok : (((sched).setup (n x)).copyCode ((book) x)).decode
      (D x).wire (w x) = some c) : ∃ b, Nonempty ((D x).Checked b (w x)) := by
    obtain ⟨m,t,b,j,y,p,s,k,d,_,e⟩ := contents ok (D x).header (D x).second
    exact ⟨b,⟨⟨k,d,m,j,y,p,s,t,ok.trans (congrArg some e)⟩⟩⟩
  apply ResponseSamplerView.casesOn input (HonestImplementationLocal.accepts input G T W)
  · intro Y a c e
    choose bit good using fun y => existsChecked (a y) (e y)
    let O := fun y => Classical.choice (good y)
    have seen (y : Y) : reflectedTree I f (n (a y)) (i (a y)) (q (a y)) =
        some (O y).tree := by
      unfold reflectedTree
      rw [localRead (a y),Option.bind_some]
      have wireEq : (M).readCopy (n (a y)) (q (a y)).transcript (i (a y)) = (D (a y)).wire :=
        congrArg (fun t => (M).readCopy _ t (i (a y))) (eq (a y))
      rw [wireEq,(O y).decoded]
      rfl
    exact ResponseSamplerView.parsed (fun y => rows (O y).tree)
      (fun y => ResponseSamplerProjection.length (D (a y)) (h (a y)) (O y))
      (fun y => decoded (D (a y)) (h (a y)) (O y) (q (a y)) (seen y))
      (ResponseSamplerContents.read (fun y => D (a y)) O (input.restrict a)
        (G.sub a) (T.restrict a) (W.restrict a))
  · intro Y a e
    apply ResponseSamplerView.missing
    intro y
    apply absent (h (a y)) (q (a y))
    unfold reflectedTree
    rw [localRead (a y),Option.bind_some]
    have wireEq : (M).readCopy (n (a y)) (q (a y)).transcript (i (a y)) = (D (a y)).wire :=
      congrArg (fun t => (M).readCopy _ t (i (a y))) (eq (a y))
    rw [wireEq,e y]
    rfl

include eq input T G J in
theorem report (K : Num r u (fun x => (M).count (n x)))
    (V : Computes r u (sample)) :
    View I f r u n (fun x => encode I f (n x) (i x) (h x) (some (q x))) := by
  apply ResponseSamplerView.casesOn input
    (ResponseSamplerSegments.flag M (i := i) input K V)
  · intro Y a v e
    have W := ResponseSamplerSegments.extract M (i := fun y => i (a y)) (input.restrict a)
      (J.restrict a) (V.restrict a) e
    exact localWord (fun y => D (a y)) (fun y => q (a y)) (fun y => h (a y))
      (fun y => eq (a y)) (input.restrict a) (T.restrict a) (G.sub a) W e
  · intro Y a e
    apply ResponseSamplerView.missing
    intro y
    apply absent (h (a y)) (q (a y))
    unfold reflectedTree
    rw [e y]
    rfl

end
end OwfCommit.ResponseSamplerReport
