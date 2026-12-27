import OwfCommit.Recording.ResponseSampler.Local
import OwfCommit.Arguments.Initialization.Coins
import OwfCommit.Recording.Estimates.PreKeyInstrument

/-! The classical stopping counter selects the number of completed cycles
before the final estimate. There is no trial at the stopping index. -/
namespace OwfCommit.RootCircuitPlan

open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open ProverInitializationScript (readout readout_label label)
open ProverInitializationCoins (coin)
open private OwfCommit.ProverInitializationCoins.mass from OwfCommit.Arguments.Initialization.Coins
open private OwfCommit.InstrumentComposition.amplitude from OwfCommit.Quantum.InstrumentComposition
open FiniteGateSet (invSqrtTwo)
open RecorderInstrument (History StoppedOutcome)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable {A E X : Type} [Fintype E] [Fintype A] {d D k p W : ℕ}

def Matches [Fintype X] (e : Fin d ↪ Fin D) (P : Plan X D k) (t : ℕ)
    (op : X → Operator d → Operator d) : Prop :=
  ∀ (B : X → Operator D) (ρ : Operator d), ((eval P t [] B).submatrix e e * ρ).trace =
    ∑ x, ((B x).submatrix e e * op x ρ).trace

def pick (p k w : ℕ) : Plan (Fin (2^w)) (2^p) k :=
  ⟨fun _ => some (coin p w),readout w⟩

theorem pick_bounded {w : ℕ} (ok : w ≤ k) : Bounded (pick p k w) 1 := by
  intro h _ G eq
  change some (coin p w) = some G at eq
  cases Option.some.inj eq
  exact ⟨fun _ => rfl, ok, (ProverInitializationCoins.length p w).trans ok⟩

theorem pick_eval {w : ℕ} (ok : w ≤ k) (B : Fin (2^w) → Operator (2^p)) :
    eval (pick p k w) 1 [] B = ∑ x, ((2^w : ℕ) : ℝ)⁻¹ • B x := by
  change (∑ x : Fin (2^w), (CoherentSimulationPad.slice (coin p w) x)ᴴ *
    B (readout w [label k x]) * CoherentSimulationPad.slice (coin p w) x) = _
  apply Finset.sum_congr rfl
  intro x _
  have hc : CoherentSimulationPad.slice (coin p w) x = invSqrtTwo^w •
      (1 : Operator (2^p)) := ProverInitializationCoins.amplitude p w x
  rw [hc,readout_label ok,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,
    Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  rw [← OwfCommit.ProverInitializationCoins.mass w x]
  ext i j : 1
  simp only [OwfCommit.InstrumentComposition.amplitude, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← sq,
    PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]

variable (C : Plan (E × Option A) D k) (c : ℕ) (L : Plan E D k) (l : ℕ)

def steps : (j : ℕ) → Plan (History E A j × E) D k
  | 0 => ResponseSamplerLocal.map L (fun v => ((),v))
  | j+1 => ResponseSamplerLocal.bind C c (fun v => ResponseSamplerLocal.map
      (steps j) (fun w => ((v,w.1),w.2)))

def iterate (cycle : E × Option A → Operator d → Operator d) :
    (j : ℕ) → History E A j → Operator d → Operator d
  | 0, _, ρ => ρ
  | j+1, (z,h), ρ => iterate cycle j h (cycle z ρ)

omit [Fintype E] [Fintype A] in
theorem steps_bounded (hc : Bounded C c) (hl : Bounded L l) (j : ℕ) :
    Bounded (steps C c L j) (j*c+l) := by
  induction j with
  | zero =>
    rw [steps,zero_mul,zero_add]
    exact bounded_map _ _ _ hl
  | succ j ih =>
    rw [steps, Nat.succ_mul, Nat.add_comm (j*c), Nat.add_assoc]
    exact bounded_bind _ _ _ hc (fun _ => bounded_map _ _ _ ih)

variable (e : Fin d ↪ Fin D) (cycle : E × Option A → Operator d → Operator d)
    (last : E → Operator d → Operator d)

theorem steps_match (hc : Matches e C c cycle) (hl : Matches e L l last) (j : ℕ)
    (B : History E A j × E → Operator D) (ρ : Operator d) :
    ((eval (steps C c L j) (j*c+l) [] B).submatrix e e * ρ).trace =
      ∑ h : History E A j, ∑ y : E,
        ((B (h,y)).submatrix e e * last y (iterate cycle j h ρ)).trace := by
  induction j generalizing ρ with
  | zero =>
    rw [steps,zero_mul,zero_add,eval_map,hl]
    change _ = ∑ h : Unit, ∑ y : E, ((B (h,y)).submatrix e e * last y ρ).trace
    conv_rhs => rw [Fintype.sum_unique]
    rfl
  | succ j ih =>
    rw [steps,Nat.succ_mul,Nat.add_comm (j*c),Nat.add_assoc,eval_bind,hc]
    change _ = ∑ h : (E × Option A) × History E A j, ∑ y : E,
      ((B (h,y)).submatrix e e * last y (iterate cycle j h.2 (cycle h.1 ρ))).trace
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    rw [eval_map,ih]
    rfl

def branch (j : Fin W) : Plan (StoppedOutcome Unit E A W) D k :=
  ResponseSamplerLocal.bind (steps C c L j.val) (j.val*c+l)
    (fun pair => constant ⟨(),j,pair⟩)

omit [Fintype E] [Fintype A] in
theorem branch_bounded (hc : Bounded C c) (hl : Bounded L l) (j : Fin W) :
    Bounded (branch C c L l j) (W*c+l) := by
  have hw : j.val*c+l ≤ W*c+l := Nat.add_le_add_right (Nat.mul_le_mul_right _ j.isLt.le) _
  unfold branch
  rw [← Nat.add_sub_of_le hw]
  exact bounded_bind _ _ _ (steps_bounded C c L l hc hl _) (fun _ => bounded_constant _ _)

omit [Fintype E] [Fintype A] in
theorem branch_eval (j : Fin W) (B : StoppedOutcome Unit E A W → Operator D) :
    eval (branch C c L l j) (W*c+l) [] B =
      eval (steps C c L j.val) (j.val*c+l) [] (fun v => B ⟨(),j,v⟩) := by
  have hw : j.val*c+l ≤ W*c+l := Nat.add_le_add_right (Nat.mul_le_mul_right _ j.isLt.le) _
  unfold branch
  rw [← Nat.add_sub_of_le hw, eval_bind]
  simp only [eval_constant]

variable (C' : Plan (E × Option A) (2^p) k) (L' : Plan E (2^p) k)
  {w : ℕ} (pow : 2^w = W)

def stopped : Plan (StoppedOutcome Unit E A W) (2^p) k :=
  ResponseSamplerLocal.bind (pick p k w) 1 (fun j => branch C' c L' l (Fin.cast pow j))

omit [Fintype E] [Fintype A] in
theorem stopped_bounded (fit : w ≤ k) (hc : Bounded C' c) (hl : Bounded L' l) :
    Bounded (stopped c l C' L' pow) (1+(W*c+l)) :=
  bounded_bind _ _ _ (pick_bounded fit) (fun _ => branch_bounded C' c L' l hc hl _)

theorem stopped_match (e' : Fin d ↪ Fin (2^p)) (fit : w ≤ k)
    (hc : Matches e' C' c cycle) (hl : Matches e' L' l last)
    (B : StoppedOutcome Unit E A W → Operator (2^p)) (ρ : Operator d) :
    ((eval (stopped c l C' L' pow) (1+(W*c+l)) [] B).submatrix e' e' * ρ).trace =
      ∑ j : Fin W, ∑ h : History E A j.val, ∑ y : E,
        ((B ⟨(),j,h,y⟩).submatrix e' e' * ((W : ℝ)⁻¹ • last y (iterate cycle j.val h ρ))).trace := by
  subst W
  have restrict (a : ℝ) (M : Fin (2^w) → Operator (2^p)) :
      (∑ x, a • M x).submatrix e' e' = ∑ x, a • (M x).submatrix e' e' := by
    ext i j : 1
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [stopped,eval_bind,pick_eval fit,restrict,Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.cast_refl,branch_eval,Matrix.smul_mul,
    Matrix.trace_smul,Matrix.mul_smul,← Finset.smul_sum]
  rw [steps_match C' c L' l e' cycle last hc hl]
  rfl

end
end OwfCommit.RootCircuitPlan
