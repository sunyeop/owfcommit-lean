import V19HonestProofStop
import V19UniformCollisionReadout

/-! Recover the accepted label directly from the relevant field of a
verified witness. The computation on invalid inputs returns no label. -/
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


open V19RoutineProofFields (guess)
open V19RoutineProofScan (field)
open V19HonestProofPeek (single)
open V19HonestProofDecoder (model select short)
open V19HonestProofShort (bit_eq)

section Words
variable {L : SharedCommitment.Copies} {m : ℕ} {w v : Word}

theorem guess_eq {l : Fin (L.count m)} (h : L.copyWitness m w l = some v) :
    guess (L.count m) w l = v := by
  rw [SharedCommitment.Copies.copyWitness,V19RoutineProofFields.parse_eq] at h
  split at h
  · simp only [bind,Option.bind] at h
    split at h
    · exact Option.some.inj h
    · contradiction
  · contradiction

private theorem short_read {H : Primitives} {k : ℕ} {S : CopySetup H k}
    {t : Transcript} {head : Header k S.keyWidth}
    {a b s d : ℕ} {tree : TreeCode H k a b s d}
    {bit mask : Bool} {key seed digest : Word} {σ : Bits (k+1)}
    (hh : S.parseHeader (r₁ := a) t = some head)
    (hf : head.second = false)
    (ok : (S.copyCode tree).decode t w = some (.branch1 bit key seed σ digest mask)) :
    w = bit :: List.ofFn σ := by
  rw [model] at ok
  split at ok
  · contradiction
  rw [hh,Option.bind_some] at ok
  unfold select at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i ne
    split at ok
    · rw [hf] at ok
      simp only [Bool.false_eq_true,ite_false] at ok
      unfold short at ok
      split at ok
      · contradiction
      obtain ⟨⟨z,b⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · cases ok
        rw [← CopySetup.decodeBits_word hx]
        cases w with
        | nil => contradiction
        | cons => rfl
      · contradiction
    · contradiction

variable {A₀ : Schedule} {R : PublicStop.Rule} {i : Fin (A₀.copies.count m)} {test : OpeningTest}
    (D : Row A₀ R m i test) (j : Fin test.dim)

theorem label_field {b : Bool} {x : Bits (A₀.inputPred m+1)}
    (ok : D.label j = some (b,x)) :
    guess (A₀.copies.count m) (test.witness j) i = b :: List.ofFn x := by
  obtain ⟨_,v,key,seed,y,mask,word,decoded⟩ := V19CompilerReadout.reveals_valid ok
  exact (guess_eq word).trans (short_read D.header D.first decoded)

def recovered : Word := ((D.label j).map fun y => List.ofFn y.2).getD []

theorem recovered_eq :
    recovered D j = if D.accepted j then
      (guess (A₀.copies.count m) (test.witness j) i).drop 1 else [] := by
  cases h : D.accepted j with
  | false => simp [recovered,D.label_none h]
  | true =>
    obtain ⟨b,x,ok⟩ := D.label_some h
    simp [recovered,ok,label_field D j ok]

theorem pick_eq (b : Bool) :
    D.pick b j = (D.accepted j && (single (guess (A₀.copies.count m) (test.witness j) i) == b)) := by
  rw [← D.pick_eq]
  cases h : D.accepted j with
  | false => simp [D.label_none h]
  | true =>
    obtain ⟨c,x,ok⟩ := D.label_some h
    rw [ok,label_field D j ok]
    rfl
end Words

variable {R : PublicStop.Rule} {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {test : X → OpeningTest} (D : ∀ x, Row (V19Grid.schedule I.wire f) R (n x) (i x) (test x))
    (j : ∀ x, Fin (test x).dim)

variable (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (D x).transcript))
    (B : Bit r u (fun x => (test x).bit (j x)))
    (V : Computes r u (fun x => (test x).witness (j x)))

variable {i₀ : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    (D₀ : ∀ x, Row (V19Grid.schedule I.wire f) (V19Abort.rule I.wire f) (n x) (i₀ x) (test x))

include hf C W input N B V in
theorem accepted (T₀ : History r u (fun x => (D₀ x).transcript)) :
    Bit r u (fun x => (D₀ x).accepted (j x)) :=
  V19HonestProofStop.verify hf C W input N T₀ V B

include input J V in
theorem label (accepted : Bit r u (fun x => (D x).accepted (j x))) :
    Computes r u (fun x => recovered (D x) (j x)) := by
  have Y := drop input (field input V J) (number input 1)
  exact (byBit input accepted Y (literal input [])).output fun _ => (recovered_eq ..).symm

include input J V in
theorem pick (accepted : Bit r u (fun x => (D x).accepted (j x))) {b : X → Bool}
    (h : Bit r u b) : Bit r u (fun x => (D x).pick (b x) (j x)) := by
  have Y := bit_eq input (V19HonestProofPeek.at_head input (field input V J)) h
  exact (both input accepted Y).output fun _ => congrArg (fun z => [z]) (pick_eq ..).symm

end
end OwfCommit.V19ClosingProof
