import OwfCommit.Recording.Controller.Concrete
import OwfCommit.Recording.Controller.Uniform
import OwfCommit.Opening.SenderCircuit.Serve

/-! The uniform clock for the registered sender delegates only the two
active measurement programs to the caller. -/
namespace OwfCommit.RecorderControllerCalendar

open ClassicalInteraction PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
open StackProgramCode WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open RecorderControllerSetup RecorderControllerNative RecorderControllerDriver
open RecorderControllerUniform (Reads codec)
open RecorderControllerConcrete (parameters operations)
open ResponseSamplerClock (Clock)
open TargetReductionMatrix (Num)
open SenderMachine (width memory interpreter)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {X : Type} {r n k s l a b z N : X → ℕ} {u : X → Word}
  {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool} (P : BitProtocol) (A : SenderMachine.Program)
  (bound : ∀ x, A.gates.fuel (n x) ≤ k x)
  (c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1))
  (U : ∀ x, Routines (parameters I f (n x) (h x) (sign x) (a x) P A) (b x)
      (width A (n x)) (k x) (s x) (l x) (z x))

local notation "Q" => (fun x => installed (parameters I f (n x) (h x) (sign x) (a x) P A) (b x))
local notation "O" => (fun x => operations I f (n x) (h x) (sign x) (a x) P A (b x) (bound x) (U x))

theorem clock (C : Code I) (W : WidthCode d)
    (input : Fits r u) (A₀ : Num r u n) (B : Num r u (fun x => (c x).val)) (K : Num r u k)
    (S : Num r u s) (L : Num r u l) (Z : Num r u z)
    (count : Num r u (fun x => (Q x).W))
    (active : Reads Q c O (fun _ => id) r u N) :
    Clock r u (fun x => driver (Q x) (c x) (O x)) (codec Q (fun _ => id)) N := by
  have one := number input 1
  have post := plus input one (plus input (times input count (plus input L Z)) L)
  refine RecorderControllerUniform.clock Q c O (fun _ => id) C W A₀ B K S one post active ?_
  intro Y e v p j t ctrl access _ J T M
  have code : SenderCircuitObserver.encode =
      ResponseSamplerOption.encode (fun x : Word × Word => GraphWire.frame x.1 ++ x.2) := by
    funext x
    rcases x with _ | ⟨_,_⟩ <;> rfl
  have law := SenderCircuitServe.send A (n := fun y => n (p y)) (k := fun y => k (p y))
    (j := j) (t := t) (c := ctrl) access.fit (access.get A₀) (access.get K) J T M
  rw [code] at law
  exact law

end
end OwfCommit.RecorderControllerCalendar
