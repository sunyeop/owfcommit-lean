import OwfCommit.Recording.ResponseSampler.Rows
import OwfCommit.Recording.SourceCircuit.Outcome
import OwfCommit.Recording.ResponseSampler.Cell
import OwfCommit.Extraction.QueryReadout.Guard
import OwfCommit.Protocol.HonestImplementation.Slots
import OwfCommit.Protocol.HonestImplementation.Local

/-! Recover both encodings of the locally accepted second-branch tree. -/
namespace OwfCommit.ResponseSamplerContents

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
open HonestImplementationSetup (Ready)
open HonestImplementationDecoder (model select long last)
open ResponseSamplerRows (rows)
open HonestImplementationCodec (second_restore)
open NativeHonestTree (Shape)
open TreeOpeningCodec (treeEncode firstEncode)

section Contents

variable {P : Primitives} {k a b s e : ℕ} {S : CopySetup P k} {T : TreeCode P k a b s e}
    {t : Transcript} {v : Word} {c : Copy k} {h : Header k S.keyWidth}

/-- In a second-branch transcript every locally accepted word selects the long decoder. -/
theorem contents (ok : (S.copyCode T).decode t v = some c)
    (hh : S.parseHeader (r₁ := a) t = some h) (second : h.second = true) :
    ∃ (m : Bits (k+1)) (tree : Tree) (bit : Bool)
      (j y p q : Bits (k+1)) (key digest : Word),
      T.secondEncode tree = v.drop 1 ∧
        c = .branch2 bit key m j y p q digest tree := by
  rw [model] at ok
  split at ok
  · contradiction
  rw [hh,Option.bind_some] at ok
  unfold HonestImplementationDecoder.select at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · unfold HonestImplementationDecoder.long at ok
    obtain ⟨⟨m,x⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨mask,ret⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    unfold HonestImplementationDecoder.last at rest
    split at rest
    · contradiction
    obtain ⟨q,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tree,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨y,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i valid
      obtain rfl := Option.some.inj rest
      simp only [HonestImplementationDecoder.lastTest,Bool.and_eq_true,beq_iff_eq] at valid
      exact ⟨m,tree,_,_,_,_,_,_,_,valid.1.1.1.1.1,rfl⟩
    · contradiction
  · contradiction

end Contents

section Decoded

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
    {test : OpeningTest} (D : Row A R n i test)
    {b : Bool} {word : Word}

theorem recovered (O : D.Checked b word) :
    (Row.code (A := A) (n := n) (i := i)).secondEncode O.tree = word.drop 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,e⟩ := contents O.decoded D.header D.second
  cases e
  exact h

end Decoded

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {A : Schedule} {R : PublicStop.Rule}
    {i : ∀ x, Fin (A.copies.count (n x))}
    {test : X → OpeningTest}
    (D : ∀ x, Row A R (n x) (i x) (test x))
    {bit : X → Bool} {word : X → Word}

theorem read (O : ∀ x, (D x).Checked (bit x) (word x))
    (input : Fits r u)
    (G : Ready r u (fun x => A.setup (n x)) (fun x => Row.code (A := A) (n := n x) (i := i x)))
    (T : History r u (fun x => (D x).wire)) (V : Computes r u word) :
    History r u (fun x => rows (O x).tree) := by
  choose v first same using fun x => (O x).first (D x)
  have V₁ := HonestImplementationRecorded.read input G T
    (z := fun x => ((O x).σ,v x)) first
  obtain ⟨_,_,C⟩ := G.cert
  apply ResponseSamplerRows.uniform input
  · exact V₁.output fun x => congrArg firstEncode (same x)
  · exact (drop input V (number input 1)).output fun x =>
      (recovered (D x) (O x)).symm.trans ((C x).second _)

end
end OwfCommit.ResponseSamplerContents
