import OwfCommit.Circuits.Ancillas.ZeroBase
import OwfCommit.Circuits.Ancillas.Verifier

/-!
# Conservative extension of the adaptive verifier

The comparison covers every supported input, oversized requests and
invalid private dimensions, with no hypothesis on history length or
reference size. The same compiled target can be used for both models.
-/
namespace OwfCommit.FreshAncilla

open ClassicalInteraction ProverInstruments
open AdaptiveVerifier (Active width transport)
open CircuitContinuation (After Equivalent Matches follow)
open AdaptiveVerifierQuery (Query)
open SharedOpening (decodeReport)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option maxRecDepth 2600

variable (V : AdaptiveVerifier.Family) {r : ℕ}

theorem zero_measured_follow (x : V.toSource.Domain) (K : After (2^width x) r)
    (ρ : JointOperator (2^width x) r) :
    follow ((zero V).measured x) K ρ = follow (V.toSource.measured x) K ρ :=
  zero_follow (V.program x) (V.valid x) (decodeReport ∘ V.output x) K ρ

theorem zero_measured (x : V.toSource.Domain) :
    Equivalent ((zero V).measured x) (V.toSource.measured x) :=
  fun K _ ρ => zero_measured_follow V x K ρ

private theorem transport_follow {a b : ℕ} (e : a = b) (S T : Action Message a)
    (h : ∀ (K : After a r) ρ, follow S K ρ = follow T K ρ)
    (K : After b r) (ρ : JointOperator b r) :
    follow (transport e S) K ρ = follow (transport e T) K ρ := by
  subst b
  exact h K ρ

theorem zero_act_follow (q : Query) (K : After q.round.d r) (ρ : JointOperator q.round.d r) :
    follow ((zero V).act q) K ρ = follow (V.toSource.act q) K ρ := by
  by_cases h : Active V.coefficient V.degree q
  · have h' : Active (zero V).coefficient (zero V).degree q := h
    rw [Family.act,dite_eq_left h',AdaptiveVerifier.Source.act,dite_eq_left h]
    exact transport_follow h.2 _ _ (zero_measured_follow V ⟨q,h⟩) K ρ
  · have h' : ¬ Active (zero V).coefficient (zero V).degree q := h
    rw [Family.act,dite_eq_right h',AdaptiveVerifier.Source.act,dite_eq_right h]

theorem zero_act (q : Query) : Equivalent ((zero V).act q) (V.toSource.act q) :=
  fun K _ ρ => zero_act_follow V q K ρ

theorem zero_verifier (q : Query) :
    Equivalent ((zero V).verifier.act q) (V.verifier.act q) :=
  zero_act V q

theorem zero_matches (I : CircuitModel.Interface) :
    Matches (zero V).verifier I ↔ Matches V.verifier I := by
  constructor
  · intro h q t K z ρ
    exact (zero_act_follow V q K ρ).symm.trans (h q K z ρ)
  · intro h q t K z ρ
    exact (zero_act_follow V q K ρ).trans (h q K z ρ)

theorem zero_target_matches : Matches (zero V).verifier V.target.denote :=
  (zero_matches V _).mpr V.target_matches

private theorem old_generated {X : Type} {R Q S : X → ℕ} {U : X → Message}
    {P : ∀ x, CircuitDefer.Program (Q x) (S x)}
    {D : ∀ x, Bits (0+S x) → Message}
    (G : Generated (q := Q) (w := fun _ => 0) R U P D) :
    CircuitFeedforward.Generated R U P (fun x h => D x (bits (w := 0) 0 h)) := by
  refine ⟨G.1,?_⟩
  obtain ⟨Λ,init,T,fin,c,k,run⟩ := G.2
  refine ⟨Λ,init,T,fin,c,k,?_⟩
  rintro ⟨x,h⟩
  have e := run ⟨x,bits (w := 0) 0 h⟩
  have same := (zeroHistory_word (bits (w := 0) 0 h)).symm
  rw [zeroHistory_bits] at same
  dsimp only at e
  rw [same] at e
  exact e

/-- The image consists exactly of the verifiers with no temporary qubits.
This is equality of the whole source description, including its observer. -/
theorem exists_zero_iff (W : Family) :
    (∃ A : AdaptiveVerifier.Family, zero A = W) ↔ ∀ x, W.work x = 0 := by
  constructor
  · rintro ⟨A,rfl⟩ x
    rfl
  · intro h
    rcases W with ⟨c,k,w,s,P,ok,D,G⟩
    have empty : w = fun _ => 0 := funext h
    subst w
    let A : AdaptiveVerifier.Family :=
      ⟨⟨c,k,s,P,ok,fun x h => D x (bits (w := 0) 0 h)⟩,old_generated G⟩
    refine ⟨A,?_⟩
    unfold zero A
    congr 1
    funext x h
    exact congrArg (D x) (bits_zeroHistory h)

end
end OwfCommit.FreshAncilla
