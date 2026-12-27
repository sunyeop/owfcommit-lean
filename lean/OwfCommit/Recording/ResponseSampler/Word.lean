import OwfCommit.Recording.ResponseSampler.Cell
import OwfCommit.Recording.SourceCircuit.Outcome
import OwfCommit.Extraction.QueryReadout.Guard
import OwfCommit.Protocol.HonestImplementation.Slots

/-! Recover the public word from an arbitrary parsed second-branch terminal position. -/
namespace OwfCommit.ResponseSamplerWord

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

theorem firstWord {H : Primitives} {n a b s d : ℕ} (S : CopySetup H n) (T : TreeCode H n a b s d)
    {t : Transcript} {z : Bits (n+1) × T.First} (ok : S.recordedFirst T t = some z) :
    (HonestImplementationPeek.get (tail a t) 0).1.take (n+1) = List.ofFn z.1 := by
  rw [CopySetup.recordedFirst] at ok
  obtain ⟨header,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · contradiction
  · unfold HonestImplementationRecorded.tail
    generalize (t.drop a).drop 2 = l at ok ⊢
    rcases l with _|⟨⟨v,(_|⟨(_|_),(_|⟨d,s⟩)⟩)⟩,r⟩ <;> try contradiction
    exact (HonestImplementationRecorded.fields S T (t := t) (h := header) (w := v) ok).1

theorem encoded {a b : ℕ} (e : a = b) (x : Bits a) :
    List.ofFn x = List.ofFn (castWord e x) := by
  subst b
  rfl

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : Secure f) (C : Code I) (W : WidthCode d) (H : Program)

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    (p : ∀ x, Position I f H (n x)) (D : ∀ x, Second I f H (n x) (i x) (p x))
    (positive : ∀ x, 1 ≤ n x)
    (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))

include T in
theorem trace : History r u (fun x => (D x).transcript) := by
  apply T.output
  intro x
  exact congrArg WordAlgorithmTrace.record ((D x).transcript_eq (0 : Fin (SenderMachine.memory H (n x))))

include input T N J C W in
theorem wire : History r u (fun x => (D x).wire) :=
  HonestImplementationSlots.history M (j := i) input (trace H p D T)
    (HonestImplementationPrograms.build f C W input N).span J

include input T N J hf C W in
theorem publicCode :
    Computes r u (fun x => record (publicWord (D x) (positive x))) := by
  have sl := slot hf C W (j := i) input N
    (fun x => (ProtocolGrid.normal_iff I.wire f _).mp (D x).normal) J
  have tr := wire C W H p D input N J T
  have a := HonestImplementationRecorded.accepted input sl tr
  apply byFlag input a
  · intro Y q z hz
    have fit := input.restrict q
    have U := tailPart fit (tailPart fit (tr.restrict q) (sl.widths.first.restrict q)) (number fit 2)
    have G := (HonestImplementationPeek.read fit U (number fit 0)).1
    have M₀ := take fit G (sl.widths.root.restrict q)
    apply (cat fit (literal fit [true]) M₀).output
    intro y
    have E := firstWord _ _ (hz y)
    dsimp only
    rw [publicWord,hz y]
    exact congrArg (fun w => true :: w)
      (E.trans (encoded (ProtocolGrid.inputWidth I.wire f (n (q y)) (positive (q y))) (z y).1))
  · intro Y q hz
    have fit := input.restrict q
    have len := (IndexedHashCircuitEval.widths C fit (N.restrict q)).2.1
    apply (cat fit (literal fit [false]) (uniformBits fit len false)).output
    intro y
    rw [publicWord,hz y]
    simp [record,List.ofFn_const]

end
end OwfCommit.ResponseSamplerWord
