import V19TargetProofDecision

/-! Uniform routing for earlier exchanges and for the selected arrival. The validity bit is computed after extending the transcript with the actual public reply. -/
namespace OwfCommit.V19TargetProofDispatch

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19TargetProofSchedule (Num BitCode)
open V19RoutineProofBit (byBit)
open V19RoutineProofEqual (words)
open V19HonestProofCases (yes no defaultCase)
open V19HonestProofBits (both)
open V19ResponderProofDriver (Emitted)
open NativeSenderOpening (Circuit)
open V19RecordProofCodec (Table encode)
open V19PrivateStopping (wire componentActive)
open V19ScheduledRecorder (choose)
open V19TargetProofActive (scheduled scheduled_some)
open V19TargetProofDecision (judge positive negative)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2300
attribute [local irreducible] V19Grid.schedule V19Abort.rule


section Read

variable {B : Circuit} {M : Type} {G : TwoPhaseCommitment.Schedule}
    {m : ℕ} {s : PublicStop.Rule} {tape : V19KeyInjection.Tape G m}
    {test : V19ResponderProofRoute.Select G m M} {active : V19PrivateStopping.Active G m}
    {history : Transcript} {out : Emitted B M} {q : V19ResponderProofDriver.Record B M}

theorem reply_data (h : V19ResponderProofRoute.reply (C := B) G m s tape history out = some q) :
    q = (history ++ [(out.1,wire G m s tape history out.1)],out.2) := by
  unfold V19ResponderProofRoute.reply at h
  dsimp only at h
  split at h
  · exact Option.some.inj h.symm
  · contradiction

theorem earlier_data {round : ℕ}
    (h : V19ResponderProofRoute.earlier (C := B) G m s test active tape round history (some out) =
      some q) :
    q = (history ++ [(out.1,wire G m s tape history out.1)],out.2) := by
  rw [V19ResponderProofRoute.earlier] at h
  split at h
  · exact reply_data h
  · contradiction

theorem arriving_data {i : Fin (G.copies.count m)}
    (h : V19ResponderProofRoute.arriving (C := B) G m s test active tape i history (some out) =
      some q) :
    q = (history ++ [(out.1,wire G m s tape history out.1)],out.2) := by
  rw [V19ResponderProofRoute.arriving] at h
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
      (Table ((V19Grid.schedule I.wire f).copies.count (n x)) (slots x) (F.width (n x)))}
    {z : ∀ x, Bits ((V19Grid.schedule I.wire f).copies.receiverCoins (n x))}
    {c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f

include hf C W

theorem reply (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) :
    Bit r u (fun x => (V19ResponderProofRoute.reply (C := D x) S (n x) R (z x)
      (t x) (e x)).isSome) := by
  have V := V19TargetProofReply.valid hf C W (z := z) h N T Z M
  apply V.output
  intro x
  simp only [V19ResponderProofRoute.reply,mark]

theorem wanted (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u (fun x => (i x).val))
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => V19ResponderProofRoute.wanted (C := D x) S (n x) R
      (choose I f (n x)) (componentActive S (n x) (c x)) (z x) (i x) (t x) (e x)) := by
  have H := judge hf C W (D := D) (e := e) (z := z) (c := c) (i := i) true h N T Z M U E J A
  apply H.output
  intro x
  exact congrArg (fun b => [b]) (positive _ _ _)

theorem allowed (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u j)
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => V19ResponderProofRoute.allowed (C := D x) S (n x) R
      (choose I f (n x)) (componentActive S (n x) (c x)) (z x) (j x) (t x) (e x)) := by
  have G := (scheduled f C W h N J).1
  apply defaultCase (o := fun x => V19PrivateStopping.scheduled S (n x) (j x)) h G (yes h)
  · intro x none
    simp only [V19ResponderProofRoute.allowed,none]
  intro Y p y sel
  have B := scheduled_some f C W (i := y) (h.restrict p) (N.restrict p) (J.restrict p) sel
  have H := judge hf C W (D := fun a => D (p a)) (e := fun a => e (p a))
    (z := fun a => z (p a)) (c := fun a => c (p a)) (i := y) false (h.restrict p)
    (N.restrict p) (T.restrict p) (Z.restrict p) (M.restrict p) (U.restrict p) (E.restrict p)
    B (A.restrict p)
  apply H.output
  intro a
  simp only [V19ResponderProofRoute.allowed,sel a]
  exact congrArg (fun b => [b]) (negative _ _ _)

theorem earlier (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u j)
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => (V19ResponderProofRoute.earlier (C := D x) S (n x) R
      (choose I f (n x)) (componentActive S (n x) (c x)) (z x) (j x) (t x) (some (e x))).isSome) := by
  have B := allowed hf C W (D := D) (e := e) (z := z) (c := c) h N T Z M U E J A
  have H := reply hf C W (D := D) (e := e) (z := z) h N T Z M
  apply (both h B H).output
  intro x
  simp only [V19ResponderProofRoute.earlier,gate]

theorem arriving (h : Fits r u) (N : Num r u n) (T : History r u t)
    (Z : BitCode r u z) (M : Computes r u (fun x => (e x).1)) (U : Num r u slots)
    (E : Computes r u (fun x => encode (e x).2.2)) (J : Num r u (fun x => (i x).val))
    (A : Num r u (fun x => (c x).val)) :
    Bit r u (fun x => (V19ResponderProofRoute.arriving (C := D x) S (n x) R
      (choose I f (n x)) (componentActive S (n x) (c x)) (z x) (i x) (t x) (some (e x))).isSome) := by
  have B := wanted hf C W (D := D) (e := e) (z := z) (c := c) (i := i) h N T Z M U E J A
  have H := reply hf C W (D := D) (e := e) (z := z) h N T Z M
  apply (both h B H).output
  intro x
  simp only [V19ResponderProofRoute.arriving,gate]

end
end OwfCommit.V19TargetProofDispatch
