import OwfCommit.Arguments.Implementation.Seed
import OwfCommit.Arguments.Implementation.Count
import OwfCommit.Recording.ResponseSampler.Select

/-! Start in the zero register without any gates, and recover the sampled slot index in unary within the public vertex bound. -/
namespace OwfCommit.ArgumentImplementationZero

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open GateStream (unary)
open ArgumentImplementationSeed (start density slice zero)
open GateOpening (inputBlank)
open MeasuredGateError (kraus)
open FiniteGateSet (gates)
open SharedOpening (blankState)
open Matrix ArgumentReduction
open SharedOpeningProgram (uniformFamily uniformGenerators uniformGenerator_polynomial Program)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.ArgumentImplementationSeed.state_eq from OwfCommit.Arguments.Implementation.Seed

def seed (p : ℕ) : ArgumentImplementationCode.Block p := ⟨0,[]⟩

private theorem cast_nil {a b : ℕ} (h : a = b) :
    (h ▸ ([] : List (SimulatorCost.Step gates a)) : List (SimulatorCost.Step gates b)) = [] := by
  subst b
  rfl

theorem empty (p : ℕ) : (seed p).word.gates = [] := cast_nil (pow_add 2 p 0)

theorem identity (p : ℕ) (s : Fin (2^(seed p).word.env)) :
    kraus (2^p) (2^(seed p).word.env) (seed p).word.columns s = 1 := by
  have h : s = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst s
  ext i j : 1
  rw [ArgumentImplementationPad.slice]
  unfold SharedOpening.Word.columns MeasuredGateError.initialized
  rw [empty]
  change ((1 : Operator (2^p*2^(seed p).word.env)) * ProverResponseLaw.insert (seed p).word.blank)
    (finProdFinEquiv (i,0)) j = _
  rw [Matrix.one_mul,Matrix.one_apply]
  change (if finProdFinEquiv (i,(0 : Fin 1)) = finProdFinEquiv (j,0) then (1:ℂ) else 0) = _
  simp

theorem initial (p : ℕ) : (seed p).initial = blankState 0 := by
  apply OwfCommit.ArgumentImplementationSeed.state_eq
  change (start (seed p).word).density = _
  rw [density]
  change (∑ i : Fin 1, slice (seed p).word i * (1 : Matrix (Fin 1) (Fin 1) ℂ) *
    (slice (seed p).word i)ᴴ) = _
  simp only [Finset.univ_unique,Finset.sum_singleton,slice,identity,Matrix.one_mul,Matrix.mul_one]
  ext i j : 1
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [Matrix.mul_apply,ProverResponseLaw.insert,ArgumentImplementationSeed.zero,blankState,
      EdgeDephasing.selectionProjector,Matrix.diagonal_apply,hi,hj,eq_comm]

variable {X : Type} {r p n : X → ℕ} {u : X → Word}

theorem source (input : Fits r u) (P : Computes r u (digits p)) :
    Computes r u (fun x => unary (p x) ++ (seed (p x)).encode) := by
  have W := VerifierInputField.unary input P
  have E := literal input [false]
  exact cat input W (cat input (cat input (cat input W E) E) E)

variable {K : ReductionModel} {R : Relation}
  (D : WitnessPreservingReduction K R) (A : Program R)
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "size" => @uniformGenerator_polynomial R

theorem slot {z : ∀ x, Bits (NPGenerator.coinCount U gen D size A (n x))}
    (input : Fits r u) (N : Computes r u (digits n))
    (T : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (digits fun x => (PermutationDecoder.binary _ (z x)).val) :=
  ResponseSamplerSelect.rank input (power input (ArgumentImplementationCount.vertices D A input N) 2) T

end
end OwfCommit.ArgumentImplementationZero
