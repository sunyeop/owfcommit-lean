import V19RecordProofCalendar
import V19ResponderProofSpace

/-! One polynomial bounds the size of the candidate table and every
control word emitted by a surviving trajectory, even for arbitrary
environment strings. -/
namespace OwfCommit.V19RecordProofCalendar

open ClassicalInteraction V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
open V19StackProofCode V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19RecordProofSetup V19RecordProofNative V19RecordProofDriver
open V19RecordProofUniform (Reads codec)
open V19RecordProofConcrete (parameters operations)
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
  {X : Type} {r n k s l a b z N : X → ℕ} {u : X → Word}
  {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool} (P : BitProtocol) (A : V19UniformSender.Program)
  (bound : ∀ x, A.gates.fuel (n x) ≤ k x)
  (c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1))
  (U : ∀ x, Routines (parameters I f (n x) (h x) (sign x) (a x) P A) (b x)
      (width A (n x)) (k x) (s x) (l x) (z x))

local notation "Q" => (fun x => installed (parameters I f (n x) (h x) (sign x) (a x) P A) (b x))
local notation "O" => (fun x => operations I f (n x) (h x) (sign x) (a x) P A (b x) (bound x) (U x))


open V19RoutineProofGrowth
open V19ResponderProofSpace (Limits)
open V19UniformSender (observer)

theorem limits (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (input : Fits r u) (A₀ : Num r u n)
    (count : Num r u (fun x => (Q x).W)) :
    ∃ B : X → ℕ, Poly r B ∧ ∀ x,
      Limits (driver (Q x) (c x) (O x)) (codec Q (fun _ => id) x)
        (V19Abort.rule I.wire f) (n x) (B x) := by
  obtain ⟨T,poly,traffic⟩ := V19HonestProofTraffic.limits hf C W
  have N₀ := V19RoutineProofJoin.size input A₀
  have t := poly.compose (a := n) N₀
  have o := N₀.fuel (observer A)
  have calendar := V19HonestProofPrograms.build f C W input A₀
  obtain ⟨_,word,_⟩ := V19HashProofEval.widths C input A₀
  have bytes := times input calendar.count (times input count (plus input word (number input 1)))
  have table := V19RoutineProofJoin.size input bytes
  refine ⟨_,(t.add table).add o,fun x => ?_⟩
  constructor
  · intro a'
    obtain ⟨left,right⟩ := traffic (n x) a'
    exact ⟨fun m h₀ => ((left m h₀).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _),
      fun v w h₀ => ((right v w h₀).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)⟩
  · intro m
    exact (V19RecordProofCodec.encode_length m).le.trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · exact Nat.zero_le _
  · intro j a' u' g y h₀
    exact (V19SendProofPlan.lengths A (n x) (k x) P j a' u' g
      (m := y.1) (next := y.2) h₀).2.trans (Nat.le_add_left _ _)

end
end OwfCommit.V19RecordProofCalendar
