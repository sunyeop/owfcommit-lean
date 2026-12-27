import OwfCommit.Circuits.RowSynthesis.Native
import OwfCommit.Circuits.RowSynthesis.Outcome
import OwfCommit.Circuits.RowSynthesis.Codec

/-! Recover the full sender coordinate, including the last observer
control, from the two measured sends by one uniform classical routine. -/
namespace OwfCommit.RowSynthesisReplies

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmBit (byBit uniformBits)
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate (natEq)
open WordAlgorithmHistory (History)
open WordAlgorithmSlice (join)
open HonestImplementationBits (both len)
open HonestImplementationCases (Bit)
open WordAlgorithmEqual (words)
open GateArithmeticPacket (cat)
open SenderMachine (Program)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PivotCircuitResponse (msg ctrl extend proceed obs)
open PivotCircuitCompute (parts)
open PivotCircuitView (Fields cap)
open RowSynthesisNative (Inputs)
open RowSynthesisCodec (coordinate)
open RowSynthesisOutcome (Point liveReply answer second read)
open ResponseSamplerOption (encode)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2300

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    {X : Type} {r : X → ℕ} {u : X → Word} {z : X → Fields} (H : Inputs r u z)
    {h : ∀ x, Bits (z x).w} {v s : ∀ x, Bits (cap A (z x))}
    (L : Computes r u (fun x => List.ofFn (h x)))
    (V : Computes r u (fun x => List.ofFn (v x)))
    (S : Computes r u (fun x => List.ofFn (s x)))

local notation "ok" => (ExchangeGrammar.rule I.wire f).valid

include hf C W H L V S in
theorem uniform :
    Computes r u (fun x => encode coordinate
      (RowSynthesisOutcome.read P A (z x).n (ok (z x).n) ((z x).offset+2*(z x).pos)
        (z x).t (z x).ctrl (InteractiveHashing.encodeRow (z x).pos (h x)) (v x) (s x))) := by
  let j := fun x => (z x).offset+2*(z x).pos
  let row := fun x => InteractiveHashing.encodeRow (z x).pos (h x)
  let o := fun x => obs P A (z x).n (j x) (z x).t (z x).ctrl (v x)
  let t := fun x => extend (z x).t (row x) (o x)
  let p := fun x => second P A (z x).n (j x) (z x).t (row x) (o x) (s x)
  have fit := H.input
  have J : Computes r u (digits j) :=
    plus fit H.offset (WordAlgorithmMul.times fit (number fit 2) H.position)
  have R : Computes r u row :=
    cat fit (uniformBits fit H.position false) (cat fit (literal fit [true]) L)
  have O : Computes r u (fun x => SenderCircuitObserver.encode (o x)) :=
    SenderCircuitObserver.report P A v fit H.security J H.transcript H.control V
  obtain ⟨a,m,c⟩ := parts o fit O
  have empty : Bit r u (fun x => (msg (o x)).isEmpty) := by
    apply (words fit m (literal fit [])).output
    intro x
    change [decide (msg (o x) = [])] = [(msg (o x)).isEmpty]
    cases msg (o x) <;> rfl
  have T : History r u t :=
    WordAlgorithmHistory.concat fit H.transcript (WordAlgorithmHistory.singleton fit m R)
  have initial : Bit r u (fun x => proceed (ok (z x).n) (z x).t (row x) (o x)) :=
    both fit (both fit a empty) (HonestImplementationStop.valid hf C W fit H.security T)
  have T₁ : Computes r u (fun x => SenderCircuitObserver.encode (p x)) :=
    SenderCircuitObserver.report P A s fit H.security (plus fit J (number fit 1)) T c S
  obtain ⟨a',m',c'⟩ := parts p fit T₁
  have T' : History r u (fun x => extend (t x) [] (p x)) :=
    WordAlgorithmHistory.concat fit T (WordAlgorithmHistory.singleton fit m' (literal fit []))
  have valid : Bit r u (fun x => liveReply (ok (z x).n) (t x) (p x)) :=
    both fit (both fit a' (natEq fit (len fit m') (number fit 1)))
      (HonestImplementationStop.valid hf C W fit H.security T')
  have res := cat fit (literal fit [true]) (join fit T' c')
  apply (byBit fit (both fit initial valid) res (literal fit [false])).output
  intro x
  dsimp only [RowSynthesisOutcome.read,answer,t,p,row,o,j]
  split <;> rfl

end
end OwfCommit.RowSynthesisReplies
