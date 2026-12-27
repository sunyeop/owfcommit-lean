import OwfCommit.Strings.External.RailAlgebra

/-!
# A physical two-rail circuit for the positive opening observable

Both labels are read on the shared data wires. Any clean implementation
of the rotation on an initialized subspace suffices, including one with
additional work wires. Only verified zero inputs are required on entry.
-/
namespace OwfCommit.LengthRail

open ClassicalInteraction Matrix EdgeDephasing SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open OpeningNativeControl (encoding)
open OpeningTerminalRail (prepareWord readWord prepare_columns)
open TerminalCircuitRail (accept forget selected)
open TerminalCircuitControlled (display lift)
open CHVBranchTransport (embed embed_embed)
open NPLocalResponse (select_intertwines)
open LengthPositive (mass)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2000

open private OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet
open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NPLocalOpening.selection_push from OwfCommit.Arguments.Provers.LocalOpening

variable {q d : ℕ}
local notation "Q" => 2^q
local notation "E[" b "]" => ProverResponseLaw.insert (encoding (q := q) b)
local notation "π[" p "]" => selectionProjector p

variable (U : Word q) (bit : Fin (2^q) → Bool) (witness : Fin (2^q) → Message)
  (P : BitProtocol) (n : ℕ) (t : Transcript)

local notation "D" => display U bit witness
local notation "C" => run (prepareWord U) * lift q
local notation "H" => π[accept] * run (readWord U)

/-- Projecting either label event in the middle gives the same data
projector on both rails, followed by uncomputation and recombination. -/
theorem kept_columns (p : Fin (2^q) → Bool) :
    kept D (fun i => p (forget i)) C =
      (1 / 2 : ℝ) • (E[false] * paths (run U) p) := by
  let f : Fin (2^(q+2)) → Bool := fun i => p (forget i)
  have event (b : Bool) :
      H * (π[f] * E[b]) =
        invSqrtTwo • ((E[false] * if b then (run U)ᴴ else 1) * π[p]) := by
    rw [select_intertwines (encoding b) f p (fun i => by simp [f]),
      ← Matrix.mul_assoc _ E[b],selected,Matrix.smul_mul]
  change H * (π[f] * (run (prepareWord U) * E[false])) = _
  rw [prepare_columns]
  change H * (π[f] * (invSqrtTwo • E[false] + invSqrtTwo • (E[true] * run U))) = _
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc π[f] E[true],
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc _ (π[f] * E[true]),
    event false,event true]
  simp only [ite_true,Bool.false_eq_true,ite_false,Matrix.mul_one,Matrix.smul_mul,
    smul_smul,OwfCommit.FiniteGateSet.scale_square,← smul_add,paths,Matrix.mul_add,
    Matrix.mul_assoc]
  ext i j : 1
  simp [Matrix.smul_apply,Complex.real_smul,mul_add]

/-- Exact signed gap of the physical preparation and terminal words. -/
theorem run_gap (σ : Operator Q) (support : selection (start bit witness P n t) σ = σ) :
    (D).score P n t false (embed C σ) - (D).score P n t true (embed C σ) =
      mass (goal bit witness P n t) (run U) σ := by
  let p := start bit witness P n t
  let r := goal bit witness P n t
  have disj (i : Fin Q) : p i = true → r i = false := by
    cases hi : bit i <;> simp [p,r,start,goal,hi]
  have unit : run U * (run U)ᴴ = 1 := Unitary.coe_mul_star_self (MeasuredGateError.wordUnitary U)
  have eq := paths_cross (run U) unit p r disj σ support
  rw [score_difference]
  change ((kept D (fun i => r (forget i)) C)ᴴ * kept D (fun i => p (forget i)) C * σ).trace.re +
    ((kept D (fun i => p (forget i)) C)ᴴ * kept D (fun i => r (forget i)) C * σ).trace.re =
      (selection r (embed (run U) σ)).trace.re / 2
  rw [kept_columns,kept_columns,inserted_cross,inserted_cross,eq.1,eq.2]
  ring

local notation "J[" e "]" => ProverResponseLaw.insert e

/-- The rotation may occupy additional work wires. Its action on the
initialized columns suffices, even when these columns carry coherences. -/
theorem run_gap_insert (e : Fin d ↪ Fin Q) (R : Operator d)
    (smallBit : Fin d → Bool) (smallWitness : Fin d → Message)
    (rotation : run U * J[e] = J[e] * R)
    (bits : ∀ i, bit (e i) = smallBit i)
    (witnesses : ∀ i, witness (e i) = smallWitness i)
    (σ : Operator d) (support : selection (start smallBit smallWitness P n t) σ = σ) :
    (D).score P n t false (embed (run (prepareWord U) * (lift q * J[e])) σ) -
    (D).score P n t true (embed (run (prepareWord U) * (lift q * J[e])) σ) =
      mass (goal smallBit smallWitness P n t) R σ := by
  have hp (i : Fin d) : start bit witness P n t (e i) = start smallBit smallWitness P n t i := by
    simp only [start,bits,witnesses]
  have hr (i : Fin d) : goal bit witness P n t (e i) = goal smallBit smallWitness P n t i := by
    simp only [goal,bits,witnesses]
  have inside : selection (start bit witness P n t) (embed J[e] σ) = embed J[e] σ := by
    rw [OwfCommit.NPLocalOpening.selection_push e _ _ hp,support]
  rw [← Matrix.mul_assoc,← embed_embed,run_gap U bit witness P n t _ inside,mass,mass,
    embed_embed,rotation,← embed_embed,OwfCommit.NPLocalOpening.selection_push e _ _ hr]
  rw [embed,Matrix.trace_mul_cycle,OwfCommit.NativeResponseSectors.insert_gram,Matrix.one_mul]

theorem source_support {k : ℕ} (b : Fin d → Bool) (wit : Fin d → Message)
    (protocol : BitProtocol) (size : ℕ) (history : Transcript)
    (ok : Fin d → Bool) (tag : Fin d → Bits k) (y : Bits k)
    (verified : ∀ i, ok i = true → protocol.verify size history (b i) (wit i) = true)
    (σ : Operator d) :
    selection (start b wit protocol size history) (selection (LengthPositive.source ok b tag y) σ) =
      selection (LengthPositive.source ok b tag y) σ := by
  let source := LengthPositive.source ok b tag y
  have sub (i : Fin d) (hi : source i = true) : start b wit protocol size history i = true := by
    simp only [source,LengthPositive.source,Bool.and_eq_true] at hi
    rw [start,Bool.and_eq_true]
    exact ⟨verified i hi.1.1,hi.1.2⟩
  ext i j : 1
  by_cases h : (source i && source j) = true
  · rw [Bool.and_eq_true] at h
    obtain ⟨hi,hj⟩ := h
    simp only [selection,sub i hi,sub j hj,Bool.true_and,ite_true]
  · unfold source at h
    simp only [selection,ite_eq_right h,ite_self]

end
end OwfCommit.LengthRail
