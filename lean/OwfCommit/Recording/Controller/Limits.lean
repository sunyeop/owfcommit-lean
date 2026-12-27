import OwfCommit.Recording.Controller.Calendar
import OwfCommit.Recording.ResponseSampler.Space

/-! One polynomial bounds the size of the candidate table and every
control word emitted by a surviving trajectory, even for arbitrary
environment strings. -/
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
  · intro j a' u' g y h₀
    exact (SenderCircuitPlan.lengths A (n x) (k x) P j a' u' g
      (m := y.1) (next := y.2) h₀).2.trans (Nat.le_add_left _ _)

end
end OwfCommit.RecorderControllerCalendar
