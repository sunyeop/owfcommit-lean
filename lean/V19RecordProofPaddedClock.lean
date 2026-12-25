import V19FlowProofExtendCode
import V19RecordProofPadded
import V19RecordProofLimits
namespace OwfCommit.V19RecordProofPadded

open ClassicalInteraction V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
open V19StackProofCode V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19RecordProofSetup V19RecordProofNative V19RecordProofDriver
open V19RecordProofUniform (Reads codec)
open V19RecordProofConcrete (parameters)
open V19ResponderProofClock (Clock)
open V19TargetProofMatrix (Num)
open V19UniformSender (width memory interpreter)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {X : Type} {r n k s l a b z N j g : X → ℕ} {u : X → Word}
  {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool} (P : BitProtocol) (A : V19UniformSender.Program)
  (bound : ∀ x, A.gates.fuel (n x) ≤ k x)
  (c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1))
  (U : ∀ x, Routines (parameters I f (n x) (h x) (sign x) (a x) P A) (b x)
      (width A (n x)+j x+2+(g x+2)) (k x) (s x) (l x) (z x))

local notation "Q" => (fun x => installed (parameters I f (n x) (h x) (sign x) (a x) P A) (b x))
local notation "O" => (fun x => operations I f (n x) (h x) (sign x) (a x) P A (b x) (j x) (g x) (bound x) (U x))


open V19ResponderProofData (Serves)

theorem initial (input : Fits r u) (A₀ : Num r u n)
    (P₀ : Num r u (fun x => width A (n x))) (left : Num r u j) (right : Num r u g) :
    Serves r u (fun x => setup (n x) A (j x) (g x) (k x)) (fun _ => 1) (fun _ _ => []) :=
  V19FlowProofExtend.serves P₀ left right (V19SendProofServe.initial A (k := k) input A₀)

theorem clock (C : Code I) (W : WidthCode d)
    (input : Fits r u) (A₀ : Num r u n) (B : Num r u (fun x => (c x).val)) (K : Num r u k)
    (P₀ : Num r u (fun x => width A (n x))) (left : Num r u j) (right : Num r u g)
    (S : Num r u s) (L : Num r u l) (Z : Num r u z)
    (count : Num r u (fun x => (Q x).W))
    (active : Reads Q c O (fun _ => id) r u N) :
    Clock r u (fun x => driver (Q x) (c x) (O x)) (codec Q (fun _ => id)) N := by
  have one := number input 1
  have post := plus input one (plus input (times input count (plus input L Z)) L)
  refine V19RecordProofUniform.clock Q c O (fun _ => id) C W A₀ B K S one post active ?_
  intro Y e v p j t ctrl access _ J T M
  have code : V19SendProofObserver.encode =
      V19ResponderProofOption.encode (fun x : Word × Word => GraphWire.frame x.1 ++ x.2) := by
    funext x
    rcases x with _ | ⟨_,_⟩ <;> rfl
  have law := V19SendProofServe.send A (n := fun y => n (p y)) (k := fun y => k (p y))
    (j := j) (t := t) (c := ctrl) access.fit (access.get A₀) (access.get K) J T M
  rw [code] at law
  exact V19FlowProofExtend.serves (access.get P₀) (access.get left) (access.get right) law

end
end OwfCommit.V19RecordProofPadded
