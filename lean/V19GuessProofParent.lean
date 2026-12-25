import V19GuessProofResume
import V19GuessProofControl

/-! Uniform finite implementation of the source guess effect with fresh parent coins. -/
namespace OwfCommit.V19GuessProofParent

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
open V19GuessProofRoot (remaining)
open V19GuessProofCompile (Device Emits Family)
open V19GuessProofSource (count plan)
open V19GuessProofMask (len)
open V19GuessProofEnvelope (entry)
open V19HeavySourceEstimate.Native (sourceGuessEffect)

variable {X : Type} {r n : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {b : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true} {negate : X → Bool}

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "sender[" x "]" => interpreter.circuit P₀ A (n x)

include hf C W in
theorem source (input : Fits r u) (R : Computes r u (digits r)) (N : Computes r u (digits n))
    (B : Computes r u (digits fun x => (b x).val)) (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (G : Bit r u negate) :
    ∃ H : ∀ x, Device (memory A (n x)), Emits r u H ∧ ∀ x,
      (H x).dilation.initᴴ * (H x).dilation.accept * (H x).dilation.init =
        sourceGuessEffect I f (sender[x]) (n x) (normal x) (b x) (i x) (negate x) (t x) (c x) := by
  have E := (V19GuessProofCapture.clocks (f := f) (normal := normal) (i := i) C W input N J).2.2
  have L := (V19GuessProofReplay.clocks (f := f) (i := i) C W input N J).2
  let lim := fun x => entry I d A (n x) (len I f (n x) (normal x) (i x))
    (remaining S₀ R₀ (n x) (i x)) (t x) (c x)
  have l : Poly r lim := V19GuessProofEnvelope.polynomial I A C W input N E L T U
  obtain ⟨k,D,bank⟩ := V19GuessProofBank.build A (b := b) hf C W input R N B l
  let q := fun x => count I f (n x) (normal x) (i x)
  let p := fun x => width A (n x)
  let w := fun x => V19CoinProofSource.width I f (n x) (normal x) (i x) +
    (V19CoinProofRoot.width I f (n x) (normal x) (i x) + 1)
  let Q : Family p k w := fun x => plan I f A (n x) (k x) (normal x) (i x) (negate x)
    (D x) (t x) (c x)
  have pre := V19CoinProofSource.size (f := f) (normal := normal) (i := i) C W input N J
  have post := V19CoinProofRoot.size (f := f) (normal := normal) (i := i) C W input N J
  have ok := V19GuessProofResume.valid A (normal := normal) (i := i) (t := t) (c := c) bank
    (fun _ => le_rfl) input
  have code : V19GuessProofControl.Code r u q Q := by
    refine ⟨input,R,(V19SendProofUniform.sizes A input N).1,bank.width,
      plus input (plus input E (number input 1)) (plus input L (number input 5)),
      plus input pre (plus input post (number input 1)),?_,?_⟩
    · intro x z
      exact V19GuessProofSource.bounded I f A (n x) (k x) (normal x) (b x) (i x)
        (negate x) (D x) (t x) (c x) (ok x) z
    · intro Y s v a y H coin
      exact V19GuessProofResume.serves A (normal := fun j => normal (a j)) (i := fun j => i (a j))
        (t := fun j => t (a j)) (c := fun j => c (a j)) (q := y)
        hf C W (V19GuessProofSafe.pull A bank H) (fun _ => le_rfl)
        H.fit (H.get N) (H.get J) (H.get T) (H.get U) (H.get G) coin
  obtain ⟨H,issued,exactness⟩ := V19GuessProofControl.build code
  refine ⟨H,issued,fun x => (exactness x).trans ?_⟩
  exact V19GuessProofSource.legal I f A (n x) (k x) (normal x) (b x) (i x)
    (negate x) (D x) (t x) (c x) (ok x)

end
end OwfCommit.V19GuessProofParent
