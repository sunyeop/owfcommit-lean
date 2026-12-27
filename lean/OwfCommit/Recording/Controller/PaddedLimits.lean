import OwfCommit.Recording.Controller.Padded
import OwfCommit.Recording.Controller.Limits

/-!
# Polynomial size bounds for the padded recorder

Bound the protocol messages, encoded table and sender control data by one polynomial in the
public input size. Padding the sender's circuit preserves the output lengths used in this
bound.
-/
namespace OwfCommit.RecorderControllerPadded

open ClassicalInteraction PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
open StackProgramCode WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open RecorderControllerSetup RecorderControllerNative RecorderControllerDriver
open RecorderControllerUniform (Reads codec)
open RecorderControllerConcrete (parameters)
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
  {X : Type} {r n k s l a b z N j g : X → ℕ} {u : X → Word}
  {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool} (P : BitProtocol) (A : SenderMachine.Program)
  (bound : ∀ x, A.gates.fuel (n x) ≤ k x)
  (c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1))
  (U : ∀ x, Routines (parameters I f (n x) (h x) (sign x) (a x) P A) (b x)
      (width A (n x)+j x+2+(g x+2)) (k x) (s x) (l x) (z x))

local notation "Q" => (fun x => installed (parameters I f (n x) (h x) (sign x) (a x) P A) (b x))
local notation "O" => (fun x => operations I f (n x) (h x) (sign x) (a x) P A (b x) (j x) (g x) (bound x) (U x))


open WordAlgorithmGrowth
open ResponseSamplerSpace (Limits)
open SenderMachine (observer)

theorem limits (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (input : Fits r u) (A₀ : Num r u n)
    (count : Num r u (fun x => (Q x).W)) :
    ∃ B : X → ℕ, Poly r B ∧ ∀ x,
      Limits (driver (Q x) (c x) (O x)) (codec Q (fun _ => id) x)
        (ExchangeGrammar.rule I.wire f) (n x) (B x) := by
  obtain ⟨T,poly,traffic⟩ := HonestImplementationTraffic.limits hf C W
  have N₀ := WordAlgorithmJoin.size input A₀
  have t := poly.compose (a := n) N₀
  have o := N₀.fuel (observer A)
  have calendar := HonestImplementationPrograms.build f C W input A₀
  obtain ⟨_,word,_⟩ := IndexedHashCircuitEval.widths C input A₀
  have bytes := times input calendar.count (times input count (plus input word (number input 1)))
  have table := WordAlgorithmJoin.size input bytes
  refine ⟨_,(t.add table).add o,fun x => ?_⟩
  constructor
  · intro a'
    obtain ⟨left,right⟩ := traffic (n x) a'
    exact ⟨fun m h₀ => ((left m h₀).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _),
      fun v w h₀ => ((right v w h₀).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)⟩
  · intro m
    exact (RecorderControllerCodec.encode_length m).le.trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · exact Nat.zero_le _
  · intro j₀ a' u' g₀ y h₀
    have out := MeasuredProgramExtend.output (j x) (g x)
      (SenderCircuitPlan.send A (n x) (k x) j₀ a' u')
    exact (SenderCircuitPlan.lengths A (n x) (k x) P j₀ a' u' g₀
      (m := y.1) (next := y.2) ((congrFun out g₀).symm.trans h₀)).2.trans (Nat.le_add_left _ _)

end
end OwfCommit.RecorderControllerPadded
