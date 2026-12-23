import V19OpeningCommonLayout
import V19OpeningCommonLayoutSemantic
import V19AdaptiveControlledWord

/-! A single basis embedding relates the two compiled words to the common
response workspace of the opening reduction. -/
namespace OwfCommit.V19OpeningCommonLayoutCore

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19OpeningCommonLayout
open V19OpeningCommonLayoutSemantic (coreDim coreInput coreOutput coreColumns reflection)
open V19SharedOpening (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse
open private OwfCommit.NativeResponseSectors.insert_gram from NativeResponseSectors

variable {p e : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)

/-- The source and both response embeddings are fixed before either word
runs. The two challenge bits select distinct sectors of the same workspace. -/
def placement : Fin (coreDim answers) ↪ Fin (2^(width p e)) :=
  V19OpeningCommonLayoutSemantic.embedding answers (inputCoord p e)
    (liveCoord (fit false) false) (liveCoord (fit true) true)
    (input_ne_live (fit false) false) (input_ne_live (fit true) true) (live_disjoint (fit false) (fit true))

theorem placement_input : (coreInput answers).trans (placement answers fit) = inputCoord p e :=
  V19OpeningCommonLayoutSemantic.embedding_input ..

theorem placement_output (b : Bool) :
    (coreOutput answers b).trans (placement answers fit) = liveCoord (fit b) b := by
  cases b <;> exact V19OpeningCommonLayoutSemantic.embedding_output ..

private theorem placement_clean (i : Fin (coreDim answers)) : spectator p e (placement answers fit i) = 0 := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  cases x with
  | inl j =>
    change spectator p e (((coreInput answers).trans (placement answers fit)) j) = _
    rw [placement_input,inputCoord,spectator_input]
  | inr j =>
    obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective j
    cases x with
    | inl k =>
      change spectator p e (((coreOutput answers false).trans (placement answers fit)) k) = _
      rw [placement_output,liveCoord,spectator_live]
    | inr k =>
      change spectator p e (((coreOutput answers true).trans (placement answers fit)) k) = _
      rw [placement_output,liveCoord,spectator_live]

noncomputable section
open scoped Classical

/-- Both literal gate words intertwine their semantic response reflection
through the same physical embedding. -/
theorem intertwines (canonical : ∀ b j, (answers b).blank j = finProdFinEquiv (j,0)) (b : Bool) :
    run (word answers fit b) * ProverResponseLaw.insert (placement answers fit) =
      ProverResponseLaw.insert (placement answers fit) * reflection answers b := by
  apply V19OpeningCommonLayout.intertwines answers fit canonical (placement answers fit)
    (placement_clean answers fit) (ProverResponseLaw.insert (coreInput answers)) (coreColumns answers b) b
  · rw [OwfCommit.V19NPLocalResponse.insert_comp,placement_input]
  · rw [coreColumns,← Matrix.mul_assoc,OwfCommit.V19NPLocalResponse.insert_comp,placement_output]

theorem coherent (canonical : ∀ b j, (answers b).blank j = finProdFinEquiv (j,0)) (a b : Bool)
    (ρ : Operator (coreDim answers)) :
    let T := ProverResponseLaw.insert (placement answers fit)
    run (word answers fit a) * (T * ρ * Tᴴ) * (run (word answers fit b))ᴴ =
      T * (reflection answers a * ρ * (reflection answers b)ᴴ) * Tᴴ :=
  V19OpeningCommonLayoutAlgebra.coherent_intertwines _ _ _ (intertwines answers fit canonical) a b ρ

/-- Save the selector while running the matching reflection on the common
physical register. Both branches use the same placement of the source. -/
def controlled : V19OpeningControlledGate.Word (width p e+2) :=
  V19AdaptiveControlledWord.word (word answers fit)

def controlledPlacement (b : Bool) : Fin (coreDim answers) ↪ Fin (2^(width p e+2)) :=
  (placement answers fit).trans (V19OpeningNativeControl.encoding b)

theorem controlled_intertwines
    (canonical : ∀ b j, (answers b).blank j = finProdFinEquiv (j,0)) (b : Bool) :
    run (controlled answers fit) * ProverResponseLaw.insert (controlledPlacement answers fit b) =
      ProverResponseLaw.insert (controlledPlacement answers fit b) * reflection answers b := by
  rw [controlled,controlledPlacement,← OwfCommit.V19NPLocalResponse.insert_comp,
    ← Matrix.mul_assoc,V19AdaptiveControlledWord.initialized (word answers fit) b,
    Matrix.mul_assoc,intertwines answers fit canonical,← Matrix.mul_assoc]

private theorem apply_rotation {q d : ℕ} (F C R : Operator q) (J O₀ O₁ : Matrix (Fin q) (Fin d) ℂ)
    (full : F * J = O₀) (cycle : C * J = O₁) (unit : Fᴴ * F = 1) (assembled : R = C * Fᴴ) :
    R * O₀ = O₁ := by
  rw [assembled,← full,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,unit,Matrix.one_mul,cycle]

theorem rotation_columns (canonical : ∀ b j, (answers b).blank j = finProdFinEquiv (j,0)) :
    run (backward (word answers fit false) ++ word answers fit true) *
        (ProverResponseLaw.insert (liveCoord (p := p) (fit false) false) * (answers false).columns) =
      ProverResponseLaw.insert (liveCoord (p := p) (fit true) true) * (answers true).columns := by
  let F := run (word answers fit false)
  let C := run (word answers fit true)
  let J := ProverResponseLaw.insert (inputCoord p e)
  let O₀ := ProverResponseLaw.insert (liveCoord (p := p) (fit false) false) * (answers false).columns
  let O₁ := ProverResponseLaw.insert (liveCoord (p := p) (fit true) true) * (answers true).columns
  have full : F * J = O₀ := initialized answers fit canonical false
  have cycle : C * J = O₁ := initialized answers fit canonical true
  have unit : Fᴴ * F = 1 :=
    Unitary.coe_star_mul_self (V19MeasuredGateError.wordUnitary (word answers fit false))
  have assembled : run (backward (word answers fit false) ++ word answers fit true) = C * Fᴴ := by
    rw [run_append,run_backward]
  exact apply_rotation F C _ J O₀ O₁ full cycle unit assembled

section Adaptive

open ArgumentReduction GraphInteraction HamiltonianProtocol ProverInstruments ProverResponseLaw
open V19NPLocalResponse V19SharedOpeningProgram

variable {R : Relation} (A : Program R) (P : BitProtocol) (n p : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) (c : Message) (ρ : State (2^p))

local notation "U" => (V19NPGenerator.install (uniformFamily R) uniformGenerators)
local notation "history" => (Prepared.live x G j t ⟨2^p,c,ρ⟩ : Prepared ((U).machines.Memory A n) P n)

abbrev adaptiveAnswers (b : Bool) : Word (2^p) (2^p) :=
  (adaptivePhysical A.toHardware n (2^p) (Query.answer n ⟨x,G,j,t,c,2^p⟩ b)).1

local notation "W" => adaptiveAnswers A n p x G j t c

def adaptiveEnv : ℕ := max (W false).env (W true).env

theorem adaptiveFit (b : Bool) : (W b).env ≤ adaptiveEnv A n p x G j t c := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

local notation "AFit" => adaptiveFit A n p x G j t c
local notation "T" => ProverResponseLaw.insert (placement W AFit)
local notation "S" => ProverResponseLaw.insert
  (V19OpeningCommonLayoutSemantic.reachedEmbedding A P n x G j t c ρ)

theorem adaptiveCanonical (b : Bool) (i : Fin (2^p)) : (W b).blank i = finProdFinEquiv (i,0) :=
  V19OpeningSourceResponse.adaptivePhysical_blank A.toHardware n (2^p) _ i

/-- The computational basis placement pairs the physical and the existing
semantic workspaces on their common input and two response sectors. The
original instrument's reserved blank rows carry zero response amplitude. -/
theorem adaptive_realization (b : Bool) :
    run (word W AFit b) * (T * Sᴴ) = (T * Sᴴ) * (responseGate history b).val := by
  have hsem := V19OpeningCommonLayoutSemantic.reached_intertwines A P n x G j t c ρ b
  have hs : (responseGate history b).valᴴ = (responseGate history b).val :=
    V19ResponseReflection.hermitian _ _
  have hc : (reflection W b)ᴴ = reflection W b := V19ResponseReflection.hermitian _ _
  have hsem' : Sᴴ * (responseGate history b).val = reflection W b * Sᴴ := by
    simpa only [Matrix.conjTranspose_mul,hs,hc] using congrArg Matrix.conjTranspose hsem
  rw [← Matrix.mul_assoc,intertwines W AFit (adaptiveCanonical A n p x G j t c),Matrix.mul_assoc,
    ← hsem',← Matrix.mul_assoc]

theorem adaptive_cross (a b : Bool) (M : Operator (workDim history)) :
    let L := T * Sᴴ
    run (word W AFit a) * (L * M * Lᴴ) * (run (word W AFit b))ᴴ =
      L * ((responseGate history a).val * M * (responseGate history b).valᴴ) * Lᴴ :=
  V19OpeningCommonLayoutAlgebra.coherent_intertwines _ _ _
    (adaptive_realization A P n p x G j t c ρ) a b M

/-- Undo the original full response and then run the cycle response,
using the same physical private input and both fixed response placements. -/
def rotationWord : V19OpeningControlledGate.Word (width p (adaptiveEnv A n p x G j t c)) :=
  backward (word W AFit false) ++ word W AFit true

theorem rotationWord_length :
    (rotationWord A n p x G j t c).length ≤
      128*((W false).gates.length + (W true).gates.length) +
        4*(adaptiveEnv A n p x G j t c+1) + 2*(adaptiveEnv A n p x G j t c+2)^3 := by
  have h₀ := word_length W AFit false
  have h₁ := word_length W AFit true
  simp only [rotationWord,backward,List.length_append,List.length_map,List.length_reverse]
  omega

theorem rotationWord_intertwines :
    run (rotationWord A n p x G j t c) * (T * Sᴴ) = (T * Sᴴ) * (rotation history).val := by
  have hphys : (run (word W AFit false))ᴴ = run (word W AFit false) := by
    rw [reflection_exact,V19ResponseReflection.hermitian]
  have hsem : (responseGate history false).valᴴ = (responseGate history false).val :=
    V19ResponseReflection.hermitian _ _
  have rotate : (rotation history).val = (responseGate history true).val * (responseGate history false).val := by
    change (responseGate history true).val * star (responseGate history false).val = _
    rw [Matrix.star_eq_conjTranspose,hsem]
  rw [rotationWord,run_append,run_backward,hphys,Matrix.mul_assoc,
    adaptive_realization A P n p x G j t c ρ false,← Matrix.mul_assoc,
    adaptive_realization A P n p x G j t c ρ true,rotate,Matrix.mul_assoc]

theorem adaptive_placed_columns (b : Bool) :
    (T * Sᴴ) * responseColumns history b =
      ProverResponseLaw.insert (liveCoord (AFit b) b) * (W b).columns := by
  rw [← V19OpeningCommonLayoutSemantic.reachedColumns A P n x G j t c ρ b,
    Matrix.mul_assoc,← Matrix.mul_assoc Sᴴ, OwfCommit.NativeResponseSectors.insert_gram,Matrix.one_mul,
    coreColumns,← Matrix.mul_assoc,OwfCommit.V19NPLocalResponse.insert_comp,placement_output]

attribute [local irreducible] V19OpeningCommonLayout.word V19SharedOpeningProgram.adaptivePhysical

/-- The literal rotation takes the original full answer columns in their
physical sector to the original cycle answer columns in the other sector. -/
theorem rotationWord_columns :
    run (rotationWord A n p x G j t c) *
        (ProverResponseLaw.insert (liveCoord (p := p) (AFit false) false) * (W false).columns) =
      ProverResponseLaw.insert (liveCoord (p := p) (AFit true) true) * (W true).columns :=
  rotation_columns (p := p) W AFit (adaptiveCanonical A n p x G j t c)

end Adaptive

end
end OwfCommit.V19OpeningCommonLayoutCore
