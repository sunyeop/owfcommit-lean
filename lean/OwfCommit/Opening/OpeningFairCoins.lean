import OwfCommit.Arguments.Provers.StreamWire
import OwfCommit.Model.VerifierScopeWitness

/-! Physical fair bits for the graph opening reduction. Each draw measures
one fresh workspace bit after H and keeps the prover's private register. -/
namespace OwfCommit.OpeningFairCoins
open Matrix ClassicalInteraction ProverInstruments InstrumentComposition
open HeavyParentInstrument FiniteGateSet VerifierScopeWitness
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open private OwfCommit.VerifierScopeWitness.forward_entry from OwfCommit.Model.VerifierScopeWitness
open private OwfCommit.InstrumentComposition.amplitude from OwfCommit.Quantum.InstrumentComposition
open private OwfCommit.NPOnlineSchedule.uniform_succ_bind from OwfCommit.Arguments.Provers.OnlineSchedule

/-- Slice the actual forward word at the outcome read from its workspace bit. -/
def column (d : ℕ) (b : Bool) : Operator d :=
  fun row col => ((physical d).circuit (preserves d)).forward
    (finProdFinEquiv (row,(if b then 1 else 0 : Fin 2))) col

theorem column_eq (d : ℕ) (b : Bool) :
    column d b = (sample (PMF.uniformOfFintype Bool) d).kraus b (0 : Fin 1) := by
  ext a c : 1
  rw [column, OwfCommit.VerifierScopeWitness.forward_entry]
  change (if a = c then invSqrtTwo else 0) = (OwfCommit.InstrumentComposition.amplitude
    ((PMF.uniformOfFintype Bool) b).toReal • (1 : Operator d)) a c
  have mass : ((PMF.uniformOfFintype Bool) b).toReal = (2 : ℝ)⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  simp only [mass,OwfCommit.InstrumentComposition.amplitude,Real.sqrt_inv,invSqrtTwo,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul]
  split <;> simp

def instrument (d : ℕ) : Instrument Bool d where
  rank _ := 1
  kraus b _ := column d b
  complete := by
    simpa only [column_eq,sample,Fintype.sum_unique] using (sample (PMF.uniformOfFintype Bool) d).complete

theorem instrument_eq (d : ℕ) : instrument d = sample (PMF.uniformOfFintype Bool) d := by
  unfold instrument
  simp only [column_eq]
  rfl

theorem branch (d r : ℕ) (b : Bool) (ρ : JointOperator d r) :
    (instrument d).branch b ρ = (1/2 : ℝ) • ρ := by
  rw [instrument_eq,sample_branch]
  simp [PMF.uniformOfFintype_apply,one_div]

variable {X : Type} {d : ℕ}

def bit (next : Bool → Program X d) : Program X d :=
  (Program.ofInstrument (instrument d)).continueWith next

theorem bit_run (next : Bool → Program X d) (ρ : State d) :
    ((bit next).run ρ) = (PMF.uniformOfFintype Bool).bind (fun b => (next b).run ρ) := by
  rw [bit,instrument_eq]
  exact NPStreamRounds.draw_law _ next ρ

/-- Use fresh copies of the same physical one-bit experiment. -/
def tape : (k : ℕ) → (Bits k → Program X d) → Program X d
  | 0,next => next (fun i => i.elim0)
  | k+1,next => bit fun b => tape k fun tail => next (Fin.cons b tail)

theorem tape_run (k : ℕ) (next : Bits k → Program X d) (ρ : State d) :
    (tape k next).run ρ = (PMF.uniformOfFintype (Bits k)).bind (fun t => (next t).run ρ) := by
  induction k with
  | zero =>
    have pure : PMF.uniformOfFintype (Bits 0) = PMF.pure (fun i => i.elim0) := by
      ext x
      simp [PMF.uniformOfFintype_apply,PMF.pure_apply,Subsingleton.elim x (fun i => i.elim0)]
    rw [pure,PMF.pure_bind]
    rfl
  | succ k ih =>
    rw [tape,bit_run,OwfCommit.NPOnlineSchedule.uniform_succ_bind]
    exact congrArg (PMF.bind _) (funext fun b => ih _)

/-- Stop drawing as soon as the countdown picks a round. -/
def countdown (next : Option ℕ → Program X d) : ℕ → Program X d
  | 0 => next none
  | k+1 => bit fun b => if b then next (some k) else countdown next k

theorem countdown_run (next : Option ℕ → Program X d) (k : ℕ) (ρ : State d) :
    ((countdown next k).run ρ) = (NPOnlineSchedule.pick k).bind fun j => (next j).run ρ := by
  induction k with
  | zero => simp [countdown,NPOnlineSchedule.pick]
  | succ k ih =>
    rw [countdown,bit_run,NPOnlineSchedule.pick,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext b
    cases b <;> simp [ih]

end
end OwfCommit.OpeningFairCoins
