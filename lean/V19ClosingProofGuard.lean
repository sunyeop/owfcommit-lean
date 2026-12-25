import V19ClosingProofMask
import V19FlowProofSpec

/-! Executing the terminal guard from the declared copy, transcript,
receiver tape, saved slot and target. -/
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

open V19FlowProofSpec (record)
open V19KeyInjection (Tape)

private theorem parsed {B : Schedule} {R : PublicStop.Rule} {S : Circuit} {m : ℕ}
    {j : Fin (B.copies.count m)} (p : V19SenderCollision.Terminal B R S m)
    (normal : B.normal m = true) :
    (V19SenderCollision.parse B R S m j p).isSome =
      let wire := B.copies.readCopy m p.transcript j
      ((B.setup m).parseHeader (r₁ := B.firstRounds m) wire).any fun h =>
        !h.second && ((B.setup m).recordedBranch1Mask (r₁ := B.firstRounds m) wire).isSome := by
  simp only [V19SenderCollision.parse,dite_eq_left normal]
  split
  · rename_i hh
    rw [hh]; rfl
  · rename_i h hh
    conv_rhs => rw [hh]
    split
    · rename_i first
      split
      · rename_i empty
        conv_rhs => simp only [Option.any, first,empty]
        rfl
      · rename_i seed mask e
        conv_rhs => simp only [Option.any, first,e]
        rfl
    · rename_i second
      conv_rhs => simp only [Option.any,Bool.eq_true_of_not_eq_false second]
      rfl

variable {R : PublicStop.Rule} {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {S : X → Circuit} (p : ∀ x, V19SenderCollision.Terminal (V19Grid.schedule I.wire f) R (S x) (n x))

include hf C W in
theorem parseFlag (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript)) :
    Some r u (fun x => V19SenderCollision.parse A R (S x) (n x) (i x) (p x)) := by
  apply branch input (V19HonestProofPrimitives.gate input N)
  · let q := Subtype.val (p := fun x => V19Parameters.output (n x) 0 < n x)
    have h := Poly.restrict input q
    have cal := V19HonestProofPrograms.build f C W h (N.restrict q)
    have G := slot hf C W (j := fun y => i (q y)) h (N.restrict q)
      (fun y => y.property) (J.restrict q)
    have L := V19HonestProofSlots.history M (j := fun y => i (q y)) h
      (T.restrict q) cal.span (J.restrict q)
    have normal := fun y => (V19Grid.normal_iff I.wire f (n (q y))).mpr y.property
    apply defaultCase h (V19HonestProofHeaders.parse h G.widths L) (literal h [false])
    · intro y e
      dsimp only
      rw [parsed _ (normal y)]
      dsimp only
      rw [e]
      rfl
    · intro Y a head ok
      have H := Poly.restrict h a
      have U := V19HonestProofHeaders.unpack H (G.sub a).widths (L.restrict a) ok
      have B := maskFlag H (G.sub a).widths (L.restrict a)
      apply (both H (neg H U.phase) B).output
      intro y
      dsimp only
      rw [parsed _ (normal (a y))]
      dsimp only
      rw [ok y]
      rfl
  · let q := Subtype.val (p := fun x => ¬ V19Parameters.output (n x) 0 < n x)
    apply (literal (Poly.restrict input q) [false]).output
    intro y
    have h : ¬ (A).normal (n (q y)) = true := fun e =>
      y.property ((V19Grid.normal_iff I.wire f _).mp e)
    dsimp only
    rw [V19SenderCollision.parse,dite_eq_right h]
    rfl

private theorem castKey {a b : ℕ} (e : a = b) (v : Bits a) :
    List.ofFn v = List.ofFn ((Equiv.cast (congrArg Bits e)) v) := by
  subst b
  rfl

variable {tape : ∀ x, Tape (V19Grid.schedule I.wire f) (n x)} {a : ∀ x, Bits (F.width (n x))}
    {entry : ∀ x, Option (Bits (F.width (n x)))}

include hf C W in
theorem digest (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (Z : Computes r u (fun x => List.ofFn (tape x)))
    (V : Computes r u (fun x => List.ofFn (a x)))
    (normal : ∀ x, (A).normal (n x) = true) :
    Computes r u (fun x => F.targetHashGame.hash (n x)
      (V19RecordedCollision.tapeKey I f (n x) (i x) (tape x)) (a x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have G := slot hf C W (j := i) input N
    (fun x => (V19Grid.normal_iff I.wire f _).mp (normal x)) J
  have K := V19HonestProofBlocks.receiver M (n := n) (i := i) (z := tape) input Z cal.recvWidth J
  have U := (V19HonestProofSplit.receiver (d := fun x => (A).treeReceiver (n x))
    (v := fun x => (M).receiverTape (n x) (tape x) (i x)) input G.widths K).1
  have H := U.output fun x => castKey (V19Grid.keyWidth I.wire f (n x))
    (((A).setup (n x)).key ((M).receiverTape (n x) (tape x) (i x)))
  apply (V19HashProofValid.evaluate C input N H V).output
  intro x
  rw [V19Grid.KeyWire.target_native]
  rfl

private theorem slot_test {w : ℕ} (e : Option (Bits w)) (a : Bits w) :
    (record e == true :: List.ofFn a) = decide (e = some a) := by
  apply Bool.eq_iff_iff.mpr
  cases e <;> simp [record,List.ofFn_injective.eq_iff]

include hf C W in
theorem matched {test : X → OpeningTest} (D : ∀ x, Row A R (n x) (i x) (test x))
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (D x).transcript))
    (Z : Computes r u (fun x => List.ofFn (tape x)))
    (V : Computes r u (fun x => List.ofFn (a x)))
    (E : Computes r u (fun x => record (entry x))) :
    Checks r u (fun x => entry x = some (a x) ∧ F.targetHashGame.hash (n x)
      (V19RecordedCollision.tapeKey I f (n x) (i x) (tape x)) (a x) = (D x).head.hash) := by
  have dg := digest hf C W (i := i) (tape := tape) (a := a) input N J Z V (fun x => (D x).normal)
  have hh := (metadata hf C W D input N J T).1
  have code := V19CircuitProofPacket.cat input (literal input [true]) V
  have e : Checks r u (fun x => entry x = some (a x)) :=
    (same input E code).output (fun x => congrArg (fun b => [b]) (slot_test (entry x) (a x)))
  exact V19RoutineProofPredicate.and input e (V19RoutineProofEqual.words input dg hh)

include hf C W in
theorem terminal (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))
    (Z : Computes r u (fun x => List.ofFn (tape x)))
    (V : Computes r u (fun x => List.ofFn (a x)))
    (E : Computes r u (fun x => record (entry x))) :
    Bit r u (fun x => (V19SenderCollision.parse A R (S x) (n x) (i x) (p x)).any fun D =>
      decide (entry x = some (a x) ∧ F.targetHashGame.hash (n x)
        (V19RecordedCollision.tapeKey I f (n x) (i x) (tape x)) (a x) = D.head.hash)) := by
  apply defaultCase input (parseFlag hf C W (i := i) p input N J T) (literal input [false])
  · intro x e; dsimp only; rw [e]; rfl
  intro Y q D h
  have U : History (fun y => r (q y)) (fun y => u (q y)) (fun y => (D y).transcript) := by
    have t : (fun y => (D y).transcript) = (fun y => (p (q y)).transcript) :=
      funext fun y => V19SenderCollision.parse_transcript _ _ _ _ _ _ (h y)
    rw [t]
    exact T.restrict q
  have a₀ := matched hf C W D (entry := fun y => entry (q y))
    (a := fun y => a (q y)) (tape := fun y => tape (q y))
    (Poly.restrict input q) (N.restrict q) (J.restrict q) U (Z.restrict q) (V.restrict q) (E.restrict q)
  apply a₀.output
  intro y
  dsimp only
  rw [h y]
  rfl

end
end OwfCommit.V19ClosingProof
