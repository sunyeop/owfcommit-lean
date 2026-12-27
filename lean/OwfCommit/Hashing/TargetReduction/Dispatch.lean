import OwfCommit.Hashing.TargetReduction.Decision

/-! Uniform routing for earlier exchanges and for the selected arrival. The validity bit is computed after extending the transcript with the actual public reply. -/
namespace OwfCommit.TargetReductionDispatch

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open TargetReductionSchedule (Num BitCode)
open WordAlgorithmBit (byBit)
open WordAlgorithmEqual (words)
open HonestImplementationCases (yes no defaultCase)
open HonestImplementationBits (both)
open ResponseSamplerDriver (Emitted)
open NativeSenderOpening (Circuit)
open RecorderControllerCodec (Table encode)
open PrivateStopping (wire componentActive)
open PreKeyRecorder (choose)
open TargetReductionActive (scheduled scheduled_some)
open TargetReductionDecision (judge positive negative)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2300
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule


section Read

variable {B : Circuit} {M : Type} {G : TwoPhaseCommitment.Schedule}
    {m : ℕ} {s : PublicStop.Rule} {tape : KeyInjection.Tape G m}
    {test : ResponseSamplerRoute.Select G m M} {active : PrivateStopping.Active G m}
    {history : Transcript} {out : Emitted B M} {q : ResponseSamplerDriver.Record B M}

theorem reply_data (h : ResponseSamplerRoute.reply (C := B) G m s tape history out = some q) :
    q = (history ++ [(out.1,wire G m s tape history out.1)],out.2) := by
  unfold ResponseSamplerRoute.reply at h
  dsimp only at h
  split at h
  · exact Option.some.inj h.symm
  · contradiction

theorem earlier_data {round : ℕ}
    (h : ResponseSamplerRoute.earlier (C := B) G m s test active tape round history (some out) =
      some q) :
    q = (history ++ [(out.1,wire G m s tape history out.1)],out.2) := by
  rw [ResponseSamplerRoute.earlier] at h
  split at h
  · exact reply_data h
  · contradiction

theorem arriving_data {i : Fin (G.copies.count m)}
    (h : ResponseSamplerRoute.arriving (C := B) G m s test active tape i history (some out) =
      some q) :
    q = (history ++ [(out.1,wire G m s tape history out.1)],out.2) := by
  rw [ResponseSamplerRoute.arriving] at h
  split at h
  · exact reply_data h
  · contradiction

end Read

theorem gate {Y : Type} (b : Bool) (o : Option Y) :
    (if b then o else none).isSome = (b && o.isSome) := by
  cases b <;> rfl

theorem mark {Y : Type} (b : Bool) (y : Y) :
    (if b then some y else none).isSome = b := by
  cases b <;> rfl

variable {X : Type} {r n slots j : X → ℕ} {u : X → Word} {t : X → Transcript}

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    {D : X → Circuit}
    {e : ∀ x, Emitted (D x)
      (Table ((ProtocolGrid.schedule I.wire f).copies.count (n x)) (slots x) (F.width (n x)))}
    {z : ∀ x, Bits ((ProtocolGrid.schedule I.wire f).copies.receiverCoins (n x))}
    {c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f

include hf C W

theorem reply (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) :
    Bit r u (fun x => (ResponseSamplerRoute.reply (C := D x) S (n x) R (z x)
      (t x) (e x)).isSome) := by
  have V := TargetReductionReply.valid hf C W (z := z) h N T Z M
  apply V.output
  intro x
  simp only [ResponseSamplerRoute.reply,mark]

theorem wanted (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u (fun x => (i x).val))
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => ResponseSamplerRoute.wanted (C := D x) S (n x) R
      (choose I f (n x)) (componentActive S (n x) (c x)) (z x) (i x) (t x) (e x)) := by
  have H := judge hf C W (D := D) (e := e) (z := z) (c := c) (i := i) true h N T Z M U E J A
  apply H.output
  intro x
  exact congrArg (fun b => [b]) (positive _ _ _)

theorem allowed (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u j)
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => ResponseSamplerRoute.allowed (C := D x) S (n x) R
      (choose I f (n x)) (componentActive S (n x) (c x)) (z x) (j x) (t x) (e x)) := by
  have G := (scheduled f C W h N J).1
  apply defaultCase (o := fun x => PrivateStopping.scheduled S (n x) (j x)) h G (yes h)
  · intro x none
    simp only [ResponseSamplerRoute.allowed,none]
  intro Y p y sel
  have B := scheduled_some f C W (i := y) (h.restrict p) (N.restrict p) (J.restrict p) sel
  have H := judge hf C W (D := fun a => D (p a)) (e := fun a => e (p a))
    (z := fun a => z (p a)) (c := fun a => c (p a)) (i := y) false (h.restrict p)
    (N.restrict p) (T.restrict p) (Z.restrict p) (M.restrict p) (U.restrict p) (E.restrict p)
    B (A.restrict p)
  apply H.output
  intro a
  simp only [ResponseSamplerRoute.allowed,sel a]
  exact congrArg (fun b => [b]) (negative _ _ _)

theorem earlier (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u j)
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => (ResponseSamplerRoute.earlier (C := D x) S (n x) R
      (choose I f (n x)) (componentActive S (n x) (c x)) (z x) (j x) (t x) (some (e x))).isSome) := by
  have B := allowed hf C W (D := D) (e := e) (z := z) (c := c) h N T Z M U E J A
  have H := reply hf C W (D := D) (e := e) (z := z) h N T Z M
  apply (both h B H).output
  intro x
  simp only [ResponseSamplerRoute.earlier,gate]

theorem arriving (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u (fun x => (i x).val))
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => (ResponseSamplerRoute.arriving (C := D x) S (n x) R
      (choose I f (n x)) (componentActive S (n x) (c x)) (z x) (i x) (t x) (some (e x))).isSome) := by
  have B := wanted hf C W (D := D) (e := e) (z := z) (c := c) (i := i) h N T Z M U E J A
  have H := reply hf C W (D := D) (e := e) (z := z) h N T Z M
  apply (both h B H).output
  intro x
  simp only [ResponseSamplerRoute.arriving,gate]

end
end OwfCommit.TargetReductionDispatch
