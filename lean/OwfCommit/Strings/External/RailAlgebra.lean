import OwfCommit.Opening.TerminalCircuit.Controlled
import OwfCommit.Strings.External.PositiveBase

/-!
# Signed interference in a recorded opening

The proof works with arbitrary matrices supported on the initial
verified zero subspace. In particular there is no division by the weight
of a branch or assumption that it is pure.
-/
namespace OwfCommit.LengthRail

open ClassicalInteraction Matrix EdgeDephasing
open CHVBranchTransport (embed)
open TerminalCircuitView (View)
open NPLocalOpening (armScore screened)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 1800

open private OwfCommit.ResponseMeasurement.proj_star OwfCommit.ResponseMeasurement.proj_sq
  from OwfCommit.Quantum.ResponseMeasurement
open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors

variable {d w : ℕ}

def start (bit : Fin d → Bool) (witness : Fin d → Message)
    (P : BitProtocol) (n : ℕ) (t : Transcript) (i : Fin d) : Bool :=
  P.verify n t (bit i) (witness i) && !(bit i)

def goal (bit : Fin d → Bool) (witness : Fin d → Message)
    (P : BitProtocol) (n : ℕ) (t : Transcript) (i : Fin d) : Bool :=
  P.verify n t (bit i) (witness i) && bit i

local notation "π[" p "]" => selectionProjector p

/-- Readout columns after retaining an opening event. -/
def kept (V : View w) (p : Fin w → Bool) (A : Matrix (Fin w) (Fin d) ℂ) :=
  π[V.accept] * V.rotation * (π[p] * A)

private theorem screen_difference (ok bit : Fin w → Bool) (ρ : Operator w) :
    screened ok bit false ρ - screened ok bit true ρ =
      π[fun i => ok i && !(bit i)] * ρ * π[fun i => ok i && bit i] +
      π[fun i => ok i && bit i] * ρ * π[fun i => ok i && !(bit i)] := by
  ext i j : 1
  cases hi : bit i <;> cases hj : bit j <;>
    simp [screened,XorHybrid.dephase,selection,selectionProjector,Matrix.mul_diagonal,
      Matrix.diagonal_mul,hi,hj] <;>
    cases ok i <;> cases ok j <;> simp

private theorem cross (V : View w) (p r : Fin w → Bool)
    (A : Matrix (Fin w) (Fin d) ℂ) (σ : Operator d) :
    (V.effect * (π[p] * embed A σ * π[r])).trace =
      ((kept V r A)ᴴ * kept V p A * σ).trace := by
  have h : V.effect =
      (π[V.accept] * V.rotation)ᴴ * (π[V.accept] * V.rotation) := by
    rw [View.effect, Matrix.conjTranspose_mul, OwfCommit.ResponseMeasurement.proj_star,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc π[V.accept],
      OwfCommit.ResponseMeasurement.proj_sq]
  rw [h]
  simp only [kept,embed,Matrix.conjTranspose_mul,OwfCommit.ResponseMeasurement.proj_star,
    ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ π[r], ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Aᴴ]
  simp only [Matrix.mul_assoc]

/-- Measuring the bit deletes exactly the two off-diagonal blocks of
the verified state. The order of subtraction is coherent minus measured. -/
theorem score_difference (V : View w) (P : BitProtocol) (n : ℕ) (t : Transcript)
    (A : Matrix (Fin w) (Fin d) ℂ) (σ : Operator d) :
    let b := (V.probe P n t).bit
    let v := (V.probe P n t).valid
    let K := kept V (fun i => v i && !(b i)) A
    let L := kept V (fun i => v i && b i) A
    V.score P n t false (embed A σ) - V.score P n t true (embed A σ) =
      (Lᴴ * K * σ).trace.re + (Kᴴ * L * σ).trace.re := by
  simp only [View.score,TerminalCircuitBlocks.Probe.score,armScore]
  rw [← Complex.sub_re,← Matrix.trace_sub,← Matrix.mul_sub,screen_difference,Matrix.mul_add,
    Matrix.trace_add,Complex.add_re]
  exact congrArg₂ (· + ·) (congrArg Complex.re (cross V _ _ A σ))
    (congrArg Complex.re (cross V _ _ A σ))

/-- The two accepted paths, prior to the two Hadamard factors. -/
def paths (R : Operator d) (p : Fin d → Bool) : Operator d :=
  π[p] + Rᴴ * π[p] * R

theorem paths_star (R : Operator d) (p : Fin d → Bool) :
    (paths R p)ᴴ = paths R p := by
  simp only [paths,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    OwfCommit.ResponseMeasurement.proj_star,Matrix.mul_assoc]

private theorem paths_product (R : Operator d) (unit : R * Rᴴ = 1) (p r : Fin d → Bool)
    (disj : π[p] * π[r] = 0) :
    paths R p * paths R r =
      π[p] * (Rᴴ * π[r] * R) + (Rᴴ * π[p] * R) * π[r] := by
  have zero : (Rᴴ * π[p] * R) * (Rᴴ * π[r] * R) = 0 := by
    rw [Matrix.mul_assoc (Rᴴ * π[p]) R,← Matrix.mul_assoc R,← Matrix.mul_assoc R,unit,
      Matrix.one_mul, Matrix.mul_assoc Rᴴ, ← Matrix.mul_assoc π[p],disj,Matrix.zero_mul,
      Matrix.mul_zero]
  rw [paths,paths,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,disj,zero,zero_add,add_zero]

theorem paths_cross (R : Operator d) (unit : R * Rᴴ = 1) (p r : Fin d → Bool)
    (disj : ∀ i, p i = true → r i = false) (σ : Operator d) (support : selection p σ = σ) :
    (paths R r * paths R p * σ).trace = (selection r (embed R σ)).trace ∧
    (paths R p * paths R r * σ).trace = (selection r (embed R σ)).trace := by
  have pr : π[p] * π[r] = 0 := by
    rw [selectionProjector,selectionProjector,Matrix.diagonal_mul_diagonal]
    ext i j : 1
    by_cases hi : p i = true
    · simp [Matrix.diagonal_apply,disj i hi]
    · simp [Matrix.diagonal_apply,hi]
  have rp : π[r] * π[p] = 0 := by
    simpa only [Matrix.conjTranspose_mul, OwfCommit.ResponseMeasurement.proj_star,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose pr
  rw [selection_eq_conjugation,OwfCommit.ResponseMeasurement.proj_star] at support
  have left : π[p] * σ = σ := by
    calc
      _ = π[p] * (π[p] * σ * π[p]) := by rw [support]
      _ = σ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
        OwfCommit.ResponseMeasurement.proj_sq,support]
  have right : σ * π[p] = σ := by rwa [left] at support
  have off : π[r] * σ = 0 := by rw [← left,← Matrix.mul_assoc,rp,Matrix.zero_mul]
  have last : σ * π[r] = 0 := by rw [← right,Matrix.mul_assoc,pr,Matrix.mul_zero]
  have result : (selection r (embed R σ)).trace = (Rᴴ * π[r] * R * σ).trace := by
    rw [selection_eq_conjugation,OwfCommit.ResponseMeasurement.proj_star,Matrix.trace_mul_cycle,
      OwfCommit.ResponseMeasurement.proj_sq,embed,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ Rᴴ]
    simp only [Matrix.mul_assoc]
  rw [result,paths_product R unit r p rp,paths_product R unit p r pr]
  constructor
  · rw [Matrix.add_mul,Matrix.trace_add,Matrix.mul_assoc _ π[p] σ,left,
      Matrix.mul_assoc π[r],Matrix.trace_mul_comm π[r],Matrix.mul_assoc _ σ,last,
      Matrix.mul_zero,Matrix.trace_zero,zero_add]
  · rw [Matrix.add_mul,Matrix.mul_assoc _ π[r] σ,off,Matrix.mul_zero,add_zero,
      Matrix.mul_assoc π[p],Matrix.trace_mul_comm π[p],Matrix.mul_assoc _ σ,right]

theorem inserted_cross (e : Fin d ↪ Fin w) (R : Operator d) (p r : Fin d → Bool)
    (σ : Operator d) :
    let K := (1 / 2 : ℝ) • (ProverResponseLaw.insert e * paths R p)
    let L := (1 / 2 : ℝ) • (ProverResponseLaw.insert e * paths R r)
    (Lᴴ * K * σ).trace.re = (paths R r * paths R p * σ).trace.re / 4 := by
  dsimp only
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.conjTranspose_mul,paths_star,
    Matrix.mul_assoc (paths R r) _ (ProverResponseLaw.insert e * _),
    ← Matrix.mul_assoc (ProverResponseLaw.insert e)ᴴ,
    OwfCommit.NativeResponseSectors.insert_gram,Matrix.one_mul,
    Matrix.trace_smul,Matrix.trace_smul,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
  ring

end
end OwfCommit.LengthRail
