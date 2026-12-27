import OwfCommit.Opening.TerminalCircuit.Rail
import OwfCommit.Opening.TerminalCircuit.View

/-! The retained recorded arm uses the same verification labels on both
rails. The native rotation and terminal Hadamard realize the specified
undo-and-plus effect on the initialized subspace. -/
namespace OwfCommit.TerminalCircuitControlled

open ClassicalInteraction Matrix ProverResponseLaw SimulatorCost FiniteGateSet
open OpeningNativeControl OpeningTerminalRail EdgeDephasing
open OpeningControlledGate (Word)
open TerminalCircuitView (View)
open TerminalCircuitBlocks (Probe)
open TerminalCircuitRail (accept forget axis sector stack)
open CHVBranchTransport (embed)
open RecordedConflict (ControlProgram)
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

open private OwfCommit.ControlledOpening.effect OwfCommit.ControlledOpening.undoPlus
  OwfCommit.ControlledOpening.blockRow from OwfCommit.Quantum.ControlledOpening
open private OwfCommit.RecordedConflict.ControlProgram.reference from OwfCommit.Recording.RecordedConflict
open private OwfCommit.NPLocalOpening.programScore from OwfCommit.Arguments.Provers.LocalOpening

variable {q : ℕ}
local notation "Q" => 2^q
local notation "J" => ProverResponseLaw.insert (sector q)

theorem gram (V : Matrix.unitaryGroup (Fin Q) ℂ) :
    (OwfCommit.ControlledOpening.effect V).submatrix (axis q) (axis q) =
      (1 / 2 : ℝ) • (stack 1 V.val * (stack 1 V.val)ᴴ) := by
  let B := OwfCommit.ControlledOpening.undoPlus V
  have right (a : Fin (Fintype.card (TerminalCircuitRail.Both q))) (i : Fin Q) :
      B i (axis q a) = (stack 1 V.val)ᴴ i a := by
    simp only [B,OwfCommit.ControlledOpening.undoPlus,OwfCommit.ControlledOpening.blockRow,
      stack,Matrix.of_apply,Matrix.conjTranspose_apply]
    cases axis q a with
    | inl j => simp [Matrix.one_apply,eq_comm]
    | inr j => rfl
  ext a b : 1
  change ((1/2 : ℝ) • (Bᴴ * B)) (axis q a) (axis q b) = _
  simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,right,
    star_star]

variable (U : Word q) (bit : Fin (2^q) → Bool) (witness : Fin (2^q) → Message)
  (P : BitProtocol) (n : ℕ) (t : Transcript)

def abstractTest : ControlProgram P n where
  dim := Q
  transcript := t
  bit := bit
  witness := witness
  origin := false
  U := MeasuredGateError.wordUnitary U

def display : View (2^(q+2)) where
  rotation := run (readWord U)
  label i := bit (forget i) :: witness (forget i)
  accept := accept

local notation "C" => abstractTest U bit witness P n t
local notation "T" => OwfCommit.RecordedConflict.ControlProgram.reference C
local notation "D" => display U bit witness

theorem effect :
    Jᴴ * (D).effect * J = (T).effect :=
  (TerminalCircuitRail.restricted U).trans (gram (MeasuredGateError.wordUnitary U)).symm

theorem label (i : Fin (Fintype.card (TerminalCircuitRail.Both q))) :
    (D).label (sector q i) = (T).bit i :: (T).witness i := by
  change bit (forget (sector q i)) :: witness (forget (sector q i)) =
    (Sum.elim bit bit (axis q i)) :: (Sum.elim witness witness (axis q i))
  simp only [sector,Function.Embedding.coeFn_mk]
  cases axis q i <;> simp

theorem equivalent (b : Bool) (σ : Operator (C).controlDim) :
    (D).score P n t b (embed J σ) = OwfCommit.NPLocalOpening.programScore C b σ := by
  let R : Probe (C).controlDim := ⟨(T).effect,
    fun i => P.verify n t ((T).bit i) ((T).witness i),(T).bit⟩
  exact Probe.restrict ((D).probe P n t) R (sector q) (effect U bit witness P n t)
    (fun i => congrArg (fun y : Message => P.verify n t (y.headD false) (y.drop 1)) (label U bit witness P n t i))
    (fun i => congrArg (fun y : Message => y.headD false) (label U bit witness P n t i)) b σ

def lift (q : ℕ) := ProverResponseLaw.insert (encoding (q := q) false)

theorem run_score {d : ℕ} (b : Bool) (A : Matrix (Fin Q) (Fin d) ℂ) (σ : Operator d) :
    (D).score P n t b (embed (run (prepareWord U) * (lift q * A)) σ) =
      OwfCommit.NPLocalOpening.programScore C b
        (embed (Real.sqrt (1/2) • (stack 1 (run U) * A)) σ) := by
  rw [lift,TerminalCircuitRail.prepared,← equivalent U bit witness P n t]
  change (D).score P n t b
      (embed (J * (Real.sqrt (1/2) • (stack 1 (run U) * A))) σ) =
    (D).score P n t b (embed J (embed (Real.sqrt (1/2) • (stack 1 (run U) * A)) σ))
  simp only [embed,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end
end OwfCommit.TerminalCircuitControlled
