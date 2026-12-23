import V19OpeningCommonLayoutAlgebra
import V19OpeningSourceResponse

/-! The original reached response reflection restricts to the shared input
and the two measured answer sectors, omitting the reserved blank rows. -/
namespace OwfCommit.V19OpeningCommonLayoutSemantic

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix ProverInstruments
open ProverResponseLaw
open V19NPLocalResponse V19SharedOpeningProgram
open V19SharedOpening (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse

variable {d : ℕ} (W : Bool → Word d d)

abbrev coreDim : ℕ := d + (d * 2^(W false).env + d * 2^(W true).env)

def coreInput : Fin d ↪ Fin (coreDim W) :=
  ⟨fun a => finSumFinEquiv (.inl a), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

def coreOutput (b : Bool) : Fin (d * 2^(W b).env) ↪ Fin (coreDim W) := by
  cases b
  · exact ⟨fun a => finSumFinEquiv (.inr (finSumFinEquiv (.inl a))), fun _ _ h =>
      Sum.inl.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))⟩
  · exact ⟨fun a => finSumFinEquiv (.inr (finSumFinEquiv (.inr a))), fun _ _ h =>
      Sum.inr.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))⟩

section Coordinates

private def combine {a b q : ℕ} (f : Fin a ↪ Fin q) (g : Fin b ↪ Fin q)
    (apart : ∀ i j, f i ≠ g j) : Fin (a+b) ↪ Fin q :=
  finSumFinEquiv.symm.toEmbedding.trans
    ⟨Sum.elim f g, by
      intro i j h
      rcases i with i | i <;> rcases j with j | j
      · exact congrArg Sum.inl (f.injective h)
      · exact (apart _ _ h).elim
      · exact (apart _ _ h.symm).elim
      · exact congrArg Sum.inr (g.injective h)⟩

@[simp] private theorem combine_left {a b q : ℕ} (f : Fin a ↪ Fin q) (g : Fin b ↪ Fin q)
    (apart : ∀ i j, f i ≠ g j) (i : Fin a) : combine f g apart (finSumFinEquiv (.inl i)) = f i := by
  simp [combine]

@[simp] private theorem combine_right {a b q : ℕ} (f : Fin a ↪ Fin q) (g : Fin b ↪ Fin q)
    (apart : ∀ i j, f i ≠ g j) (i : Fin b) : combine f g apart (finSumFinEquiv (.inr i)) = g i := by
  simp [combine]

variable {q : ℕ} (J : Fin d ↪ Fin q) (L : Fin (d * 2^(W false).env) ↪ Fin q)
  (H : Fin (d * 2^(W true).env) ↪ Fin q)
  (jL : ∀ i j, J i ≠ L j) (jH : ∀ i j, J i ≠ H j) (lH : ∀ i j, L i ≠ H j)

/-- Assemble one embedding from a private input sector and two disjoint
response sectors, retaining every physical answer row of each branch. -/
def embedding : Fin (coreDim W) ↪ Fin q :=
  combine J (combine L H lH) (by
    intro i z
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective z
    · rw [combine_left]
      exact jL i a
    · rw [combine_right]
      exact jH i a)

@[simp] theorem embedding_input : (coreInput W).trans (embedding W J L H jL jH lH) = J := by
  apply Function.Embedding.ext
  intro i
  change embedding W J L H jL jH lH (finSumFinEquiv (.inl i)) = J i
  rw [embedding, combine_left]

def outputPlace (b : Bool) : Fin (d * 2^(W b).env) ↪ Fin q := by
  cases b
  · exact L
  · exact H

@[simp] theorem embedding_output (b : Bool) :
    (coreOutput W b).trans (embedding W J L H jL jH lH) =
      outputPlace W L H b := by
  apply Function.Embedding.ext
  cases b <;> intro i
  · change embedding W J L H jL jH lH (finSumFinEquiv (.inr (finSumFinEquiv (.inl i)))) = L i
    rw [embedding, combine_right, combine_left]
  · change embedding W J L H jL jH lH (finSumFinEquiv (.inr (finSumFinEquiv (.inr i)))) = H i
    rw [embedding, combine_right, combine_right]

end Coordinates

noncomputable section

local notation "E[" e "]" => ProverResponseLaw.insert e

def coreColumns (b : Bool) : Matrix (Fin (coreDim W)) (Fin d) ℂ :=
  E[coreOutput W b] * (W b).columns

def reflection (b : Bool) : Operator (coreDim W) :=
  V19ResponseReflection.matrix E[coreInput W] (coreColumns W b)

section Reached

variable {R : Relation} (A : Program R) (P : BitProtocol) (n : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) (c : Message) (ρ : State d)

local notation "U" => (V19NPGenerator.install (uniformFamily R) uniformGenerators)
local notation "history" => (Prepared.live x G j t ⟨d,c,ρ⟩ : Prepared ((U).machines.Memory A n) P n)
local notation "answer" b => adaptivePhysical A.toHardware n d (Query.answer n ⟨x,G,j,t,c,d⟩ b)
local notation "words" => (fun b => (answer b).1)
local notation "place[" b "]" => V19OpeningSourceResponse.placedCoord A P n x G j t c ρ b

open private OwfCommit.V19OpeningSourceResponse.input_away_from_place from V19OpeningSourceResponse

private theorem responses_apart (a : Fin (d * 2^(words false).env)) (b : Fin (d * 2^(words true).env)) :
    place[false] a ≠ place[true] b := by
  intro h
  change finSumFinEquiv (.inr _) = finSumFinEquiv (.inr _) at h
  have h' := Sum.inr.inj (finSumFinEquiv.injective h)
  change finSumFinEquiv (.inl _) = finSumFinEquiv (.inr _) at h'
  cases finSumFinEquiv.injective h'

/-- The shared private input and the exact measured response rows embed
in their existing places in the reached semantic workspace. -/
def reachedEmbedding : Fin (coreDim words) ↪ Fin (workDim history) :=
  embedding words (initCoord history) place[false] place[true]
    (OwfCommit.V19OpeningSourceResponse.input_away_from_place A P n x G j t c ρ false)
    (OwfCommit.V19OpeningSourceResponse.input_away_from_place A P n x G j t c ρ true)
    (responses_apart A P n x G j t c ρ)

local notation "T" => reachedEmbedding A P n x G j t c ρ

@[simp] theorem reachedEmbedding_input : (coreInput words).trans T = initCoord history := by
  simp [reachedEmbedding]

@[simp] theorem reachedEmbedding_output (b : Bool) : (coreOutput words b).trans T = place[b] := by
  cases b <;> simp [reachedEmbedding, outputPlace]

theorem reachedColumns (b : Bool) : E[T] * coreColumns words b = responseColumns history b := by
  rw [coreColumns, ← Matrix.mul_assoc, OwfCommit.V19NPLocalResponse.insert_comp, reachedEmbedding_output]
  rw [V19OpeningSourceResponse.placedCoord, ← OwfCommit.V19NPLocalResponse.insert_comp,
    Matrix.mul_assoc, V19OpeningSourceResponse.measured_embed]
  rfl

/-- The full reached gate acts as the compressed reflection on the common
coordinates and as the identity on the omitted native blank rows. -/
theorem reachedGate_extension (b : Bool) :
    (responseGate history b).val = V19SZKForwardLift.extend T (reflection words b) := by
  let M := E[T]
  let J := E[coreInput words]
  let B := coreColumns words b
  have input : M * J = E[initCoord history] := by
    rw [show M * J = E[T] * E[coreInput words] from rfl,
      OwfCommit.V19NPLocalResponse.insert_comp, reachedEmbedding_input]
  have output : M * B = responseColumns history b := reachedColumns A P n x G j t c ρ b
  rw [V19SZKForwardLift.extend_eq]
  change V19ResponseReflection.matrix E[initCoord history] (responseColumns history b) =
    M * V19ResponseReflection.matrix J B * Mᴴ + (1 - M * Mᴴ)
  rw [← input, ← output]
  unfold V19ResponseReflection.matrix
  rw [← Matrix.mul_sub, Matrix.conjTranspose_mul, Matrix.mul_sub M 1,
    Matrix.mul_one, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel

/-- Both original response gates intertwine through the same embedding.
This preserves products and coherent cross-branch blocks on the workspace. -/
theorem reached_intertwines (b : Bool) :
    (responseGate history b).val * E[T] = E[T] * reflection words b := by
  rw [reachedGate_extension]
  exact V19SZKForwardLift.extend_injection T (reflection words b)

end Reached
end
end OwfCommit.V19OpeningCommonLayoutSemantic
