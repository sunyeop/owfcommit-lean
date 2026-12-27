import OwfCommit.Circuits.Ancillas.Uniform
import OwfCommit.Circuits.Ancillas.LogDefs
import OwfCommit.Circuits.Ancillas.Continuation

/-!
# Compiling a logged call while preserving the observer

Only the retained width and the gate word change. The measured temporary
width, the observation input and the original report function agree
definitionally. One hardware description serves every input in the domain.
-/
namespace OwfCommit.FreshAncilla.Simple

open CircuitDefer (Uniform)
open CircuitModel (Network machine)
open CircuitContinuation (Equivalent)
open SharedOpeningProgram (Hardware)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 2600

variable {X : Type} {r q b : X → ℕ} {z : X → Message}
  {C : ∀ x, Simple (q x)} {mask : ∀ x, Bits (b x)}

theorem uniform_logged (F : Fits r z) (Q : Computes r z (digits q))
    (B : Computes r z (digits b)) (U : Uniform r z (fun x => (C x).body))
    (L : ∀ x, (C x).work ≤ b x) (M : Computes r z (fun x => List.ofFn (mask x))) :
    Uniform r z (fun x => ((C x).logged (b x) (L x) (mask x)).body) := by
  obtain ⟨W,S⟩ := (uniform_iff F Q).mp U
  exact uniform F (plus F Q B) W
    (logged_uniform (A := fun x => (C x).gates) F Q W B S L M)

theorem generated_logged (F : Fits r z) (Q : Computes r z (digits q))
    (B : Computes r z (digits b))
    (G : Generated r z (q := q) (w := fun x => (C x).work) (s := fun _ => 0)
      (fun x => (C x).body) (fun x => (C x).answer))
    (L : ∀ x, (C x).work ≤ b x) (M : Computes r z (fun x => List.ofFn (mask x))) :
    Generated r z (q := fun x => q x+b x) (w := fun x => (C x).work) (s := fun _ => 0)
      (fun x => ((C x).logged (b x) (L x) (mask x)).body) (fun x => (C x).answer) := by
  obtain ⟨U,O⟩ := (generated_iff F).mp G
  exact (generated_iff F).mpr ⟨uniform_logged F Q B U L M,O⟩

theorem compile_logged (F : Fits r z) (Q : Computes r z (digits q))
    (B : Computes r z (digits b))
    (G : Generated r z (q := q) (w := fun x => (C x).work) (s := fun _ => 0)
      (fun x => (C x).body) (fun x => (C x).answer))
    (L : ∀ x, (C x).work ≤ b x) (M : Computes r z (fun x => List.ofFn (mask x))) :
    ∃ P : Hardware,
      Compiled r z (q := fun x => q x+b x) (w := fun x => (C x).work) (s := fun _ => 0)
        (fun x => ((C x).logged (b x) (L x) (mask x)).body) (fun x => (C x).answer) P ∧
      ∀ x, Equivalent ((C x).logged (b x) (L x) (mask x)).run
        ((Network.ofHardware P).denote.act (r x) (2^(q x+b x)) (z x)) ∧
        Equivalent ((C x).logged (b x) (L x) (mask x)).run
          ((machine P).act (r x) (2^(q x+b x)) (z x)) := by
  obtain ⟨U,O⟩ := (generated_iff F).mp (generated_logged F Q B G L M)
  obtain ⟨P,H⟩ := compile_uniform (q := fun x => q x+b x) (w := fun x => (C x).work) U F O
  refine ⟨P,H,fun x => ?_⟩
  let D := (C x).logged (b x) (L x) (mask x)
  exact ⟨deferred D.body D.valid _ _ _ D.answer (H.network.load x) (H.network.read x),
    deferred D.body D.valid _ _ _ D.answer (H.stack.load x) (H.stack.read x)⟩

end
end OwfCommit.FreshAncilla.Simple
