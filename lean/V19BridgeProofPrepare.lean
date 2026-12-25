import V19BridgeProofCode
import V19BootProofWord

/-! A unitary on the full output register needs no measured workspace. Its only Kraus operator is the requested word. -/
namespace OwfCommit.V19BridgeProofPrepare

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet ProverInstruments
open V19GateStream (rawStep)
open V19DecodeProofWalk (Steps)
open V19BridgeProofCode (Block Last)
open V19CHVBranchTransport (embed)
open V19BootProofWord (position)
open V19UniformSender (initialized initialized_target)
open V19GateOpening (Read)
open V19MeasuredGateError (kraus)
open ProverResponseLaw (insert)
open NativeSenderOpening (readEffect)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

open private OwfCommit.V19UniformSender.prepare_eq OwfCommit.V19UniformSender.read_eq from V19UniformSender
open private OwfCommit.NativeResponseSectors.multiply_insert from NativeResponseSectors

variable {p : ℕ}

def direct (w : Steps p) : Block p := ⟨0,w⟩

theorem position_zero (i : Fin 1) (j : Fin (2^p)) : position p (e := 0) i j = j := by
  apply Fin.ext
  have h := V19OpeningCommonLayoutPadding.pair_value p 0 j i
  simpa [position] using h

theorem single (w : Steps p) (i : Fin 1) :
    kraus (2^p) 1 (direct w).word.columns i = run w := by
  ext a b : 1
  refine (V19BootProofWord.columns p 0 w i a b).trans ?_
  rw [OwfCommit.NativeResponseSectors.multiply_insert,position_zero,position_zero]

theorem prepared (w : Steps p) (σ : Operator (2^p)) :
    (direct w).prepare.apply σ = embed (run w) σ := by
  unfold Block.prepare
  rw [← OwfCommit.V19UniformSender.prepare_eq _ (initialized_target _)]
  change (∑ i : Fin 1, kraus (2^p) 1 (direct w).word.columns i * σ *
    (kraus (2^p) 1 (direct w).word.columns i)ᴴ) = _
  simp only [Finset.univ_unique,Finset.sum_singleton,single,embed]

theorem read (B : Block p) (f : Fin (2^B.env) → Bool) :
    readEffect (B.read f) true =
      ∑ i : Fin (2^B.env), if f i then
        (kraus (2^p) (2^B.env) B.word.columns i)ᴴ * kraus (2^p) (2^B.env) B.word.columns i
        else 0 := by
  unfold Block.read
  rw [← OwfCommit.V19UniformSender.read_eq _ (initialized_target B.word)]
  change (∑ i : Fin (2^B.env), (if f i then kraus (2^p) (2^B.env) B.word.columns i else 0)ᴴ *
    (if f i then kraus (2^p) (2^B.env) B.word.columns i else 0)) = _
  apply Finset.sum_congr rfl
  intro i _
  cases h : f i <;> simp

end
end OwfCommit.V19BridgeProofPrepare
