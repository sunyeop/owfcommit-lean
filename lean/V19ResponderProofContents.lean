import V19ResponderProofRows
import V19SourceDeviceProofOutcome
import V19ResponderProofCell
import V19ClosingProofGuard
import V19HonestProofSlots
import V19HonestProofLocal

/-! Recover both encodings of the locally accepted second-branch tree. -/
namespace OwfCommit.V19ResponderProofContents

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
open V19HonestProofSetup (Ready)
open V19HonestProofDecoder (model select long last)
open V19ResponderProofRows (rows)
open V19HonestProofCodec (second_restore)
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
  unfold V19HonestProofDecoder.select at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · unfold V19HonestProofDecoder.long at ok
    obtain ⟨⟨m,x⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨mask,ret⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    unfold V19HonestProofDecoder.last at rest
    split at rest
    · contradiction
    obtain ⟨q,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tree,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨y,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i valid
      obtain rfl := Option.some.inj rest
      simp only [V19HonestProofDecoder.lastTest,Bool.and_eq_true,beq_iff_eq] at valid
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
  have V₁ := V19HonestProofRecorded.read input G T
    (z := fun x => ((O x).σ,v x)) first
  obtain ⟨_,_,C⟩ := G.cert
  apply V19ResponderProofRows.uniform input
  · exact V₁.output fun x => congrArg firstEncode (same x)
  · exact (drop input V (number input 1)).output fun x =>
      (recovered (D x) (O x)).symm.trans ((C x).second _)

end
end OwfCommit.V19ResponderProofContents

