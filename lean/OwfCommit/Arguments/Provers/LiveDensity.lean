import OwfCommit.Arguments.Provers.ExternalPreparation
import OwfCommit.Arguments.Provers.FallbackGap
import OwfCommit.Arguments.Provers.AdaptiveFinish
import OwfCommit.Arguments.Provers.PathMean

/-! On cross-bit entries the graph opening density is obtained entirely
from live outputs of the actual selected-slot interaction. -/
namespace OwfCommit.NPLiveDensity

open Matrix ArgumentReduction HamiltonianProtocol ProverInstruments ProverResponseLaw
open NPOpeningAttack
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

attribute [local reducible] NPResponseRegisters.length NativeResponseSectors.sectors

open private OwfCommit.NPExternalPreparation.screen_cases from OwfCommit.Arguments.Provers.ExternalPreparation

variable {K : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction K R}
  {A : U.Program} {base : BitProtocol} {n size : ℕ} (valid : PublicStop.Rule)
  (index : Fin size ≃ (before U D A (valid.protocol base) n).support) (m : ℕ)
  (capacity : NPResponseRegisters.Capacity index m) (positive : 0 < m)

local notation "P₀" => valid.protocol base
local notation "Prepared₀" => Prepared (U.machines.Memory A n) P₀ n
local notation "μ₀" => before U D A P₀ n
local notation "L₀" => NPResponseRegisters.length index m capacity positive
local notation "S₀" => NativeResponseSectors.sectors index m
local notation "prep[" e "," i "]" =>
  NPResponsePreparation.localPreparation (NPGraphPreparation.atEdge L₀ e) S₀ i

private def reindex (e : Fin m) (i : Fin size) (p : Prepared₀) (same : (index i).val = p) :
    Preparation p.quantum.1 (L₀).test.dim :=
  cast (congrArg (fun q : Prepared₀ => Preparation q.quantum.1 (L₀).test.dim) same)
    (prep[e,i])

private def lookup (e : Fin m) (p : Prepared₀) : Preparation p.quantum.1 (L₀).test.dim :=
  if h : p ∈ (μ₀).support then
    reindex valid index m capacity positive e (index.symm ⟨p,h⟩) p
      (congrArg Subtype.val (index.apply_symm_apply ⟨p,h⟩))
  else NPAdaptiveFinish.reject _ _

private theorem lookup_index (e : Fin m) (i : Fin size) :
    lookup valid index m capacity positive e (index i).val = prep[e,i] := by
  unfold lookup
  rw [dite_eq_left (index i).property]
  let agrees (j : Fin size) := ∀ h : (index j).val = (index i).val,
    reindex valid index m capacity positive e j (index i).val h = prep[e,i]
  have here : agrees i := fun _ => rfl
  have eq : agrees (index.symm (index i)) := (congrArg agrees (index.symm_apply_apply i)).mpr here
  exact eq _

/-- The rectangular continuation from the actual live posterior. A report
outside the finite support receives the rejecting preparation. -/
def finish (e : Fin m) (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d : ℕ} (c : U.Control A n) (σ : State d) : Preparation d (L₀).test.dim :=
  lookup valid index m capacity positive e (.live x G j t ⟨d,c,σ⟩)

theorem finish_outside (e : Fin m) (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d : ℕ} (c : U.Control A n) (σ : State d)
    (outside : (.live x G j t ⟨d,c,σ⟩ : Prepared₀) ∉ (μ₀).support) :
    finish valid index m capacity positive e x G j t c σ = NPAdaptiveFinish.reject d (L₀).test.dim := by
  unfold finish lookup
  exact dite_eq_right outside

/-- Attach the continuation only to a live selected-wire report. -/
def value (e : Fin m) : Option Prepared₀ → Operator (L₀).test.dim
  | some (.live x G j t ⟨_,c,σ⟩) => (finish valid index m capacity positive e x G j t c σ).apply σ.density
  | _ => 0

@[simp] theorem value_live (e : Fin m) (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices)
    {d : ℕ} (c : U.Control A n) (σ : State d) :
    value valid index m capacity positive e (some (.live x G j t ⟨d,c,σ⟩)) =
      (finish valid index m capacity positive e x G j t c σ).apply σ.density := rfl

private def live : Prepared₀ → Bool
  | .live .. => true
  | _ => false

private theorem value_some (e : Fin m) (p : Prepared₀) :
    value valid index m capacity positive e (some p) =
      if live valid p then (lookup valid index m capacity positive e p).apply p.quantum.2.density else 0 := by
  cases p with
  | abort G => rfl
  | fallback G π s r => rfl
  | live x G j t st =>
    rcases st with ⟨d,c,σ⟩
    rfl

private theorem nonlive_shape (p : Prepared₀) (h : live valid p = false) :
    (∃ G, p = .abort G) ∨ (∃ G π s r, p = .fallback G π s r) := by
  cases p with
  | abort G => exact Or.inl ⟨G,rfl⟩
  | fallback G π s r => exact Or.inr ⟨G,π,s,r,rfl⟩
  | live _ _ _ _ _ => cases h

/-- At the chosen slot, every verified or unverified cross-bit entry of
the actual graph preparation equals the mean over live selected paths. -/
theorem mean_distinct_bits (e : Fin m) (u v : Fin (L₀).test.dim) (different : (L₀).test.bit u ≠ (L₀).test.bit v) :
    NPPathMean.mean (NPSelectedWire.selected U D A P₀ n valid e.val)
      (value valid index m capacity positive e) u v =
        ((NPGraphPreparation.atEdge L₀ e).apply (L₀).round.density) u v := by
  let : Finite (μ₀).support := Finite.of_equiv (Fin size) index
  have finite : (μ₀).support.Finite := Set.toFinite _
  rw [NPSelectedWire.selected_eq,NPPathMean.map _ _ _ finite,NPPathMean.enumerated _ index,
    NPExternalPreparation.atEdge_selected valid index m capacity positive e,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let p := (index i).val
  let screen := NPSelectedWire.screen U A P₀ n valid e.val
  have mass := NPExternalPreparation.selected_mass U D A P₀ n valid e.val p
  change (NPSelectedWire.selected U D A P₀ n valid e.val) (some p) =
    if screen p = some p then (μ₀) p else 0 at mass
  change ((μ₀) p).toReal • value valid index m capacity positive e (screen p) u v =
    (((NPSelectedWire.selected U D A P₀ n valid e.val (some p)).toReal : ℂ) •
      (prep[e,i]).apply p.quantum.2.density) u v
  rw [mass]
  rcases OwfCommit.NPExternalPreparation.screen_cases U A P₀ n valid e.val p with rejected | accepted
  · change screen p = none at rejected
    rw [rejected]
    simp [value]
  · change screen p = some p at accepted
    rw [accepted]
    simp only [ite_true,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    rw [value_some]
    cases actual : live valid p
    · rcases nonlive_shape valid p actual with ⟨G,abort⟩ | ⟨G,π,s,r,fallback⟩
      · have missing : screen p = none := by rw [abort]; rfl
        have impossible : (none : Option Prepared₀) = some p := missing.symm.trans accepted
        cases impossible
      · have zero := NPFallbackGap.atEdge_local_fallback index m capacity positive
          e i fallback p.quantum.2.density u v different
        simp only [Bool.false_eq_true,ite_false,Matrix.zero_apply,zero,mul_zero]
    · simp only [ite_true]
      exact congrArg (fun X : Preparation p.quantum.1 (L₀).test.dim =>
        (((μ₀) p).toReal : ℂ) * X.apply p.quantum.2.density u v)
        (lookup_index valid index m capacity positive e i)

end
end OwfCommit.NPLiveDensity
