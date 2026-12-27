import OwfCommit.Circuits.Printing.Measure
import OwfCommit.Circuits.Ancillas.Participant
import OwfCommit.Circuits.Ancillas.Source

/-!
# One length-uniform unitary for an entire adaptive call family

The private width and the number of records may vary at the same
length. Each measured work outcome and each intermediate history has
the correct joint operator. Indices outside the encoding carry zero.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CircuitDefer (Program Valid)
open FreshAncilla (suffix slice)
open CircuitSimulatorSource (act)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmCalc (Fits)
open WordAlgorithmPair (pair bounded)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

variable {X : Type} {q w s r : X → ℕ} {u : X → Message}
  {A : ∀ x, Program (q x+w x) (s x)}

structure Realizes (r : X → ℕ) (u : X → Message)
    (A : ∀ x, Program (q x+w x) (s x)) (F : Family) : Prop where
  uniform : F.Uniform
  cost : Poly r (fun x => F.size (pair r u x).length)
  ready : ∀ x, q x+w x+s x+2 ≤ F.data (pair r u x).length
  recorded : ∀ x (a : Fin (2^w x)) (b : Bits (s x)) {t} (ρ : JointOperator (2^q x) t),
    measured F (pair r u x) (w x) (s x) (suffix a b) ρ =
      some (act (slice (A x) a b) ρ)
  outside : ∀ x (b : Fin (2^(w x+s x+2))), (∀ a z, b ≠ suffix a z) →
    ∀ {t} (ρ : JointOperator (2^q x) t), measured F (pair r u x) (w x) (s x) b ρ = some 0

theorem realize (fit : Fits r u) (U : CircuitDefer.Uniform r u A)
    (ok : ∀ x, Valid (A x)) :
    ∃ F, Realizes r u A F := by
  obtain ⟨W,e⟩ := deferred_writer fit U
  obtain ⟨F,h⟩ := compile W
  refine ⟨F,h.uniform,h.uniform.bounded.compose
    (a := fun x => (pair r u x).length) (bounded (self r) fit),?_,?_,?_⟩
  · intro x
    have le := h.port (pair r u x)
    rw [e] at le
    have g := (deferred (A x)).packet.size.trans le
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans g)
  · exact fun x a b {_} ρ => history (A x) h (e x) (ok x) a b ρ
  · exact fun x b bad {_} ρ => outside (A x) h (e x) (ok x) b bad ρ

theorem verifier (V : FreshAncilla.Family) :
    ∃ F, Realizes AdaptiveVerifier.size AdaptiveVerifier.input
      V.program F :=
  realize (AdaptiveVerifier.fits _ _) V.ready.1 V.valid

theorem participant (B : CircuitFreshParticipant.Family) :
    ∃ F, Realizes AdaptiveSender.Input.n AdaptiveSender.input
      (fun x : B.Domain => B.program x.n x.w) F :=
  realize (AdaptiveSender.fits _ _) B.uniform (fun x => B.valid x.n x.w)

theorem source (B : CircuitFreshSource.Source) :
    ∃ F, Realizes id CircuitAdaptiveSource.request B.operations F :=
  realize CircuitAdaptiveSource.fits
    ((FreshAncilla.generated_iff CircuitAdaptiveSource.fits).mp B.generated).1 B.valid

end
end OwfCommit.PrintedCircuit.Static
