import V19HonestProofStop
import V19HonestProofBlocks
import V19UniformCollisionReadout

/-! Exact recognition of the first-branch packet, including malformed input. -/
namespace OwfCommit.V19ClosingProof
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
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening V19OpeningReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


open private OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked from TwoPhaseCommitment
local notation "atPair" => V19HonestProofPeek.get
local notation "tail" => V19HonestProofRecorded.tail

private theorem packet_eq {H : Primitives} {k : ℕ} (S : CopySetup H k) (a : ℕ) (t : Transcript) :
    S.recordedBranch1Mask (r₁ := a) t =
      if (atPair (tail a t) 0).2 == [true] then S.parseMasked (atPair (tail a t) 0).1 else none := by
  unfold CopySetup.recordedBranch1Mask V19HonestProofRecorded.tail
  generalize (t.drop a).drop 2 = v
  rcases v with _|⟨⟨w,(_|⟨(_|_),(_|⟨b,z⟩)⟩)⟩,l⟩ <;> rfl

section Packet
variable {k a b : X → ℕ} {H : X → Primitives} {S : ∀ x, CopySetup (H x) (k x)}
    {t : X → Transcript}

theorem maskFlag (input : Fits r u) (D : Widths r u S a b) (T : History r u t) :
    Some r u (fun x => (S x).recordedBranch1Mask (r₁ := a x) (t x)) := by
  have L := tailPart input (tailPart input T D.first) (number input 2)
  obtain ⟨V,B⟩ := V19HonestProofPeek.read input L (number input 0)
  have good := same input B (literal input [true])
  apply (both input good (masked input D V)).output
  intro x
  dsimp only
  rw [packet_eq]
  unfold V19HonestProofRecorded.tail
  cases (atPair (((t x).drop (a x)).drop 2) 0).2 == [true] <;> rfl

theorem maskData (input : Fits r u) (D : Widths r u S a b) (T : History r u t)
    {s : ∀ x, Bits (S x).seedWidth} {m : X → Bool}
    (ok : ∀ x, (S x).recordedBranch1Mask (r₁ := a x) (t x) = some (s x,m x)) :
    Computes r u (fun x => List.ofFn (s x)) ∧ Bit r u m := by
  have L := tailPart input (tailPart input T D.first) (number input 2)
  have V := (V19HonestProofPeek.read input L (number input 0)).1
  have h (x : X) : (S x).parseMasked (atPair (tail (a x) (t x)) 0).1 = some (s x,m x) := by
    have e := ok x
    rw [packet_eq] at e
    split at e
    · exact e
    · contradiction
  exact ⟨(take input V D.seed).output fun x => (masked_data _ (h x)).1,
    (drop input V D.seed).output fun x => (masked_data _ (h x)).2⟩

end Packet

private theorem symm_cast {a b : ℕ} (e : a = b) (v : Bits b) :
    List.ofFn v = List.ofFn ((Equiv.cast (congrArg Bits e)).symm v) := by
  subst b
  rfl

open private OwfCommit.V19PhysicalReadout.targetBit from V19PhysicalReadout

variable {R : PublicStop.Rule} {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {test : X → OpeningTest}
    (D : ∀ x, Row (V19Grid.schedule I.wire f) R (n x) (i x) (test x))

include hf C W in
theorem metadata (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (D x).transcript)) :
    Computes r u (fun x => (D x).head.hash) ∧
    Computes r u (fun x => List.ofFn (D x).seed) ∧ Bit r u (fun x => (D x).mask) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have G := slot hf C W (j := i) input N
    (fun x => (V19Grid.normal_iff I.wire f _).mp (D x).normal) J
  have L := V19HonestProofSlots.history M (j := i) input T cal.span J
  exact ⟨(V19HonestProofHeaders.unpack input G.widths L (fun x => (D x).header)).hash,
    maskData input G.widths L (fun x => (D x).packet)⟩

include hf C W in
theorem target (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (D x).transcript))
    (positive : ∀ x, 1 ≤ n x) {a : ∀ x, Bits (F.width (n x))}
    (V : Computes r u (fun x => List.ofFn (a x))) :
    Bit r u (fun x => OwfCommit.V19PhysicalReadout.targetBit (D x) (positive x) (a x)) := by
  obtain ⟨_,seed,mask⟩ := metadata hf C W D input N J T
  have A₀ := V.output fun x => symm_cast (V19Grid.inputWidth I.wire f (n x) (positive x)) (a x)
  exact V19RoutineProofBit.xor input mask ((V19HonestProofPrimitives.build hf C W input N).bit seed A₀)

end
end OwfCommit.V19ClosingProof
