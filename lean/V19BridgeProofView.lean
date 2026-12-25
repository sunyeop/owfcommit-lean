import V19BridgeProofPrepare
import V19BridgeProofOutput
import V19LastProofView

/-! Implement a terminal view by the supplied preparation and read unitaries and a bitwise basis measurement. Both opening scores agree exactly. -/
namespace OwfCommit.V19BridgeProofView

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

open V19BridgeProofPrepare (direct prepared)
open V19BridgeProofOutput (output slice)
open V19LastProofView (View)
open EdgeDephasing (selectionProjector)
open V19NPLocalOpening (armScore)
open V19StackProofCode (Word)

theorem effect {p : ℕ} (w : Steps p) (f : Fin (2^p) → Bool) :
    readEffect ((output w).read f) true = (run w)ᴴ * selectionProjector f * run w := by
  rw [V19BridgeProofPrepare.read]
  ext a b : 1
  rw [Matrix.sum_apply,Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (if f i then ((kraus (2^p) (2^p) (output w).word.columns i)ᴴ *
    kraus (2^p) (2^p) (output w).word.columns i) else 0) a b = _
  by_cases h : f i = true
  · rw [ite_eq_left h,Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [Matrix.conjTranspose_apply,selectionProjector,Matrix.diagonal_mul,slice,h]
    · intro j _ ne
      rw [slice,ite_eq_right ne,mul_zero]
  · simp [selectionProjector,Matrix.diagonal_mul,h]

variable (p : ℕ) (prepare read : Steps p) (label : Fin (2^p) → Word) (accept : Fin (2^p) → Bool)

def last : Last p := ⟨direct prepare,output read,accept,label⟩

theorem score (P : BitProtocol) (n : ℕ) (t : Transcript) (ρ : State (2^p)) (b : Bool) :
    OpeningMixture.score ((last p prepare read label accept).test t ρ) P n b =
      (View.mk (run read) label accept).score P n t b (embed (run prepare) ρ.density) := by
  rw [← V19NPLocalOpening.openingTest_score]
  change armScore (readEffect ((output read).read accept) true)
    (fun i => P.verify n t ((label i).headD false) ((label i).drop 1))
    (fun i => (label i).headD false) b ((direct prepare).prepare.apply ρ.density) = _
  rw [prepared,effect]
  rfl

end
end OwfCommit.V19BridgeProofView
