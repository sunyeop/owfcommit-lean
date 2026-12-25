import V19ResponderProofCell
import V19SourceDeviceProofOutcome
import V19ClosingProofGuard
import V19HonestProofSlots

/-! Recover the public word from an arbitrary parsed second-branch terminal position. -/
namespace OwfCommit.V19ResponderProofWord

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

theorem firstWord {H : Primitives} {n a b s d : ℕ} (S : CopySetup H n) (T : TreeCode H n a b s d)
    {t : Transcript} {z : Bits (n+1) × T.First} (ok : S.recordedFirst T t = some z) :
    (V19HonestProofPeek.get (tail a t) 0).1.take (n+1) = List.ofFn z.1 := by
  rw [CopySetup.recordedFirst] at ok
  obtain ⟨header,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · contradiction
  · unfold V19HonestProofRecorded.tail
    generalize (t.drop a).drop 2 = l at ok ⊢
    rcases l with _|⟨⟨v,(_|⟨(_|_),(_|⟨d,s⟩)⟩)⟩,r⟩ <;> try contradiction
    exact (V19HonestProofRecorded.fields S T (t := t) (h := header) (w := v) ok).1

theorem encoded {a b : ℕ} (e : a = b) (x : Bits a) :
    List.ofFn x = List.ofFn (castWord e x) := by
  subst b
  rfl

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : Secure f) (C : Code I) (W : WidthCode d) (H : Program)

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    (p : ∀ x, Position I f H (n x)) (D : ∀ x, Second I f H (n x) (i x) (p x))
    (positive : ∀ x, 1 ≤ n x)
    (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))

include T in
theorem trace : History r u (fun x => (D x).transcript) := by
  apply T.output
  intro x
  exact congrArg V19RoutineProofTrace.record ((D x).transcript_eq (0 : Fin (V19UniformSender.memory H (n x))))

include input T N J C W in
theorem wire : History r u (fun x => (D x).wire) :=
  V19HonestProofSlots.history M (j := i) input (trace H p D T)
    (V19HonestProofPrograms.build f C W input N).span J

include input T N J hf C W in
theorem publicCode :
    Computes r u (fun x => record (publicWord (D x) (positive x))) := by
  have sl := slot hf C W (j := i) input N
    (fun x => (V19Grid.normal_iff I.wire f _).mp (D x).normal) J
  have tr := wire C W H p D input N J T
  have a := V19HonestProofRecorded.accepted input sl tr
  apply byFlag input a
  · intro Y q z hz
    have fit := input.restrict q
    have U := tailPart fit (tailPart fit (tr.restrict q) (sl.widths.first.restrict q)) (number fit 2)
    have G := (V19HonestProofPeek.read fit U (number fit 0)).1
    have M₀ := take fit G (sl.widths.root.restrict q)
    apply (cat fit (literal fit [true]) M₀).output
    intro y
    have E := firstWord _ _ (hz y)
    dsimp only
    rw [publicWord,hz y]
    exact congrArg (fun w => true :: w)
      (E.trans (encoded (V19Grid.inputWidth I.wire f (n (q y)) (positive (q y))) (z y).1))
  · intro Y q hz
    have fit := input.restrict q
    have len := (V19HashProofEval.widths C fit (N.restrict q)).2.1
    apply (cat fit (literal fit [false]) (uniformBits fit len false)).output
    intro y
    rw [publicWord,hz y]
    simp [record,List.ofFn_const]

end
end OwfCommit.V19ResponderProofWord

