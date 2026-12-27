import OwfCommit.Protocol.HonestImplementation.Stop
import OwfCommit.Binding.Reduction.UniformCollisionReadout

/-! Recover the accepted label directly from the relevant field of a
verified witness. The computation on invalid inputs returns no label. -/
namespace OwfCommit.QueryReadout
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
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening OpeningReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


open WordAlgorithmFields (guess)
open WordAlgorithmScan (field)
open HonestImplementationPeek (single)
open HonestImplementationDecoder (model select short)
open HonestImplementationShort (bit_eq)

section Words
variable {L : SharedCommitment.Copies} {m : ℕ} {w v : Word}

theorem guess_eq {l : Fin (L.count m)} (h : L.copyWitness m w l = some v) :
    guess (L.count m) w l = v := by
  rw [SharedCommitment.Copies.copyWitness,WordAlgorithmFields.parse_eq] at h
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
  obtain ⟨_,v,key,seed,y,mask,word,decoded⟩ := CompilerReadout.reveals_valid ok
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

variable {R : PublicStop.Rule} {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {test : X → OpeningTest} (D : ∀ x, Row (ProtocolGrid.schedule I.wire f) R (n x) (i x) (test x))
    (j : ∀ x, Fin (test x).dim)

variable (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (D x).transcript))
    (B : Bit r u (fun x => (test x).bit (j x)))
    (V : Computes r u (fun x => (test x).witness (j x)))

variable {i₀ : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    (D₀ : ∀ x, Row (ProtocolGrid.schedule I.wire f) (ExchangeGrammar.rule I.wire f) (n x) (i₀ x) (test x))

include hf C W input N B V in
theorem accepted (T₀ : History r u (fun x => (D₀ x).transcript)) :
    Bit r u (fun x => (D₀ x).accepted (j x)) :=
  HonestImplementationStop.verify hf C W input N T₀ V B

include input J V in
theorem label (accepted : Bit r u (fun x => (D x).accepted (j x))) :
    Computes r u (fun x => recovered (D x) (j x)) := by
  have Y := drop input (field input V J) (number input 1)
  exact (byBit input accepted Y (literal input [])).output fun _ => (recovered_eq ..).symm

include input J V in
theorem pick (accepted : Bit r u (fun x => (D x).accepted (j x))) {b : X → Bool}
    (h : Bit r u b) : Bit r u (fun x => (D x).pick (b x) (j x)) := by
  have Y := bit_eq input (HonestImplementationPeek.at_head input (field input V J)) h
  exact (both input accepted Y).output fun _ => congrArg (fun z => [z]) (pick_eq ..).symm

end
end OwfCommit.QueryReadout
