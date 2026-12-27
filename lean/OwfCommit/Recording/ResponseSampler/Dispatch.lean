import OwfCommit.Recording.ResponseSampler.Codec
import OwfCommit.Hashing.TargetReduction.Dispatch
import OwfCommit.Recording.ResponseSampler.Engine

/-! Successful dispatch appends one validated public exchange and preserves both private classical fields. -/
namespace OwfCommit.ResponseSamplerDispatch

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerData ResponseSamplerCompose
open ResponseSamplerOption (encode)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerDriver
open ClassicalInteraction NativeSenderOpening
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open WordAlgorithmScan (wrap project)
open GraphWire (frame)
open ResponseSamplerCodec (Codec)
open ResponseSamplerOption (byCode failed present)
set_option maxRecDepth 2400
open PrivateStopping (Active componentActive wire)
open BranchExecution (answerAt)
open KeyInjection (Tape)
open ResponseSamplerRoute (reply earlier arriving)
open PreKeyRecorder (choose)
open RecorderControllerCodec (Table)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open PooledInverterInstrument (Component)
open IndexedWireHash (Code)
set_option maxHeartbeats 1400000
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {X : Type} {r n slots j : X → ℕ} {u : X → Word} {t : X → Transcript}
  {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : Secure f) (C : Code I) (W : WidthCode d)

abbrev lists (I : Index F) (f : FunctionFamily d) (m s : ℕ) :=
  Table ((ProtocolGrid.schedule I.wire f).copies.count m) s (F.width m)

def codec (I : Index F) (f : FunctionFamily d) (m s : ℕ) (D : Circuit)
    (g : D.Control → Word) : Codec D (lists I f m s) :=
  ⟨g,RecorderControllerCodec.encode⟩

variable {D : X → Circuit} {g : ∀ x, (D x).Control → Word}
    {e : ∀ x, Emitted (D x) (lists I f (n x) (slots x))}
    {z : ∀ x, Tape (ProtocolGrid.schedule I.wire f) (n x)}
    {c : ∀ x, Component I f (n x)}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "A" => fun x => codec I f (n x) (slots x) (D x) (g x)


variable (h : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x)))
    (E : Computes r u (fun x => (codec I f (n x) (slots x) (D x) (g x)).out (e x)))

include hf C W h N T Z E

theorem routed {q : ∀ x, Option (Record (D x) (lists I f (n x) (slots x)))}
    (flag : Computes r u (fun x => [(q x).isSome]))
    (value : ∀ x y, q x = some y →
      y = (t x ++ [((e x).1,wire S (n x) R (z x) (t x) (e x).1)],(e x).2)) :
    Computes r u (fun x => encode ((A) x).state (q x)) := by
  obtain ⟨B,G,L⟩ := ResponseSamplerCodec.unpack (a := A) (e := e) h E
  have Y := TargetReductionReply.extended hf C W (z := z) h N T Z B
  let q₀ := fun x => (t x ++ [((e x).1,wire S (n x) R (z x) (t x) (e x).1)],(e x).2)
  have stored := ResponseSamplerCodec.store (a := A) (y := q₀) h Y G L
  have valid := present (f := q₀) (e := fun x => ((A) x).state) h stored
  apply ResponseSamplerOption.byFlag (o := q) h flag
  · intro Y p y eq
    apply (valid.restrict p).output
    intro i
    simp only [eq,value _ _ (eq i),q₀]
  · intro Y p eq
    apply (literal (h.restrict p) [false]).output
    intro i
    simp only [eq,encode]

theorem plain :
    Computes r u (fun x => encode ((A) x).state
      (ResponseSamplerRoute.reply (C := D x) S (n x) R (z x) (t x) (e x))) := by
  apply routed (D := D) (g := g) (e := e) (z := z) hf C W h N T Z E
  · have M := (ResponseSamplerCodec.unpack (a := A) (e := e) h E).1
    exact TargetReductionDispatch.reply hf C W (D := D) (e := e) (z := z) h N T Z M
  · exact fun _ _ eq => TargetReductionDispatch.reply_data eq

variable (U : Computes r u (digits slots)) (B : Computes r u (digits fun x => (c x).val))
include U B

theorem earlierCode (J : Computes r u (digits j)) :
    Computes r u (fun x => encode ((A) x).state
      (earlier (C := D x) S (n x) R (PreKeyRecorder.choose I f (n x))
        (componentActive S (n x) (c x)) (z x) (j x) (t x) (some (e x)))) := by
  apply routed (D := D) (g := g) (e := e) (z := z) hf C W h N T Z E
  · obtain ⟨M,_,L⟩ := ResponseSamplerCodec.unpack (a := A) (e := e) h E
    exact TargetReductionDispatch.earlier hf C W (D := D) (e := e) (z := z) (c := c)
      h N T Z M U L J B
  · exact fun _ _ eq => TargetReductionDispatch.earlier_data eq

theorem arrivalCode (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => encode ((A) x).state
      (arriving (C := D x) S (n x) R (PreKeyRecorder.choose I f (n x))
        (componentActive S (n x) (c x)) (z x) (i x) (t x) (some (e x)))) := by
  apply routed (D := D) (g := g) (e := e) (z := z) hf C W h N T Z E
  · obtain ⟨M,_,L⟩ := ResponseSamplerCodec.unpack (a := A) (e := e) h E
    exact TargetReductionDispatch.arriving hf C W (D := D) (e := e) (z := z) (c := c) (i := i)
      h N T Z M U L J B
  · exact fun _ _ eq => TargetReductionDispatch.arriving_data eq


end
end OwfCommit.ResponseSamplerDispatch
