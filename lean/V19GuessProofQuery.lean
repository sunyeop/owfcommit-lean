import V19GuessProofNative
import V19GuessProofParent
import V19RecordProofRequest
import V19TargetProofInputs

/-! Generate both native continuation measurements on the actual record query and its designated copy. -/
namespace OwfCommit.V19GuessProofQuery

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofSub
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width)
open V19FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open V19UniformSender (interpreter memory)
open V19GuessProofCompile (Device Emits)
open V19RecordProofRequest (Prefix Query cost)
open V19TargetProofSchedule (Num)
open V19UniformCollisionRegistration (Request)
open V19HeavyInstalledEstimate (component)
open V19HeavySourceEstimate.Native (sourceGuessEffect)
open V19GuessEffect (binaryEffect)
open V19RoutineProofRelease (literal)

variable {X : Type} {r n L : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter)
    {v : Query L (fun x => (V19Grid.schedule I.wire f).copies.count (n x)) → Word}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)
    (normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)
    (H : Fits r u) (R : Num r u r) (N : Num r u n)
    (P : Prefix r u (cost r) v id)

local notation "Y" => Query L (fun x => (V19Grid.schedule I.wire f).copies.count (n x))
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "sender[" y "]" => interpreter.circuit P₀ a.sender (n (y).x)
local notation "slot[" y "]" => component I f (n (y).x) (y).i

include q C W H R N P in
theorem fields :
    Num (cost r) v (cost r) ∧ Num (cost r) v (fun y => n y.x) ∧
    Num (cost r) v (fun y => (slot[y]).val) ∧ Bit (cost r) v (fun _ => a.orientation) := by
  have Z := P.base.get N
  have A := V19TargetProofInputs.data I f q a C W P.base.fit Z
  have B := A.component (fun y => y.i) P.site
  exact ⟨P.base.get R,Z,B,P.base.get (literal H [a.orientation])⟩

include q hf C W H R N P in
theorem source :
    ∃ D : ∀ y : Y, Device (memory a.sender (n y.x)), Emits (cost r) v D ∧ ∀ y,
      (D y).dilation.initᴴ * (D y).dilation.accept * (D y).dilation.init =
        sourceGuessEffect I f (sender[y]) (n y.x) (normal y.x) (slot[y]) y.i a.orientation
          y.t.val y.h.val := by
  obtain ⟨R',N',B,G⟩ := fields I f q a C W H R N P
  exact V19GuessProofParent.source (f := f) (n := fun y : Y => n y.x)
    (normal := fun y => normal y.x) (b := fun y => slot[y]) (i := fun y => y.i)
    (t := fun y => y.t.val) (c := fun y => y.h.val)
    hf C W a.sender P.base.fit R' N' B P.site P.history P.ctrl G

include q hf C W H R N P in
theorem root :
    ∃ D : ∀ y : Y, Device (memory a.sender (n y.x)), Emits (cost r) v D ∧ ∀ y,
      (D y).dilation.initᴴ * (D y).dilation.accept * (D y).dilation.init =
        binaryEffect (C := sender[y]) I f (n y.x) R₀ a.orientation (normal y.x)
          (slot[y]) y.i y.t.val y.w.val y.h.val := by
  obtain ⟨R',N',B,G⟩ := fields I f q a C W H R N P
  exact V19GuessProofNative.root (f := f) (n := fun y : Y => n y.x)
    (normal := fun y => normal y.x) (b := fun y => slot[y]) (i := fun y => y.i)
    (t := fun y => y.t.val) (m := fun y => y.w.val) (c := fun y => y.h.val)
    hf C W a.sender P.base.fit R' N' B P.site P.history P.mask P.ctrl G

end
end OwfCommit.V19GuessProofQuery
