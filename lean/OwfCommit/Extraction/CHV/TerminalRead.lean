import OwfCommit.Extraction.CHV.OperationalPooledCHV
import OwfCommit.Recording.HeavySources.WitnessInstrument

/-! Terminal witness readout for the CHV inverter. At a given history the
first measurement retains only the observed record. The return circuit
reads the full witness on a first match, and otherwise applies the
record-controlled isometry before it reads the second opening. -/
namespace OwfCommit.CHVTerminalRead

open NativeSourceInversion TerminalWitness
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.NativeSourceInversion.record_trace OwfCommit.NativeSourceInversion.lastMatch
  from OwfCommit.Extraction.NativeSourceInversion
open private OwfCommit.HeavyWitnessInstrument.option_pmf_ext from OwfCommit.Recording.HeavySources.WitnessInstrument
open private OwfCommit.HeavyTransfer.bind_toReal from OwfCommit.Extraction.HeavyTransfer

/-- Born sampling conditional on reaching a branch of mass `q`.
Missing mass and zero-norm branches both yield an abort. -/
def sample {A : Type} [Fintype A] (q : ℝ) (mass : A → ℝ)
    (pos : ∀ a, 0 ≤ mass a) (bound : ∑ a, mass a ≤ q) : PMF (Option A) :=
  finishLaw (fun a => mass a / q)
    (fun a => div_nonneg (pos a) ((Finset.sum_nonneg fun a _ => pos a).trans bound))
    (by
      rw [← Finset.sum_div]
      rcases eq_or_lt_of_le ((Finset.sum_nonneg fun a _ => pos a).trans bound) with h | h
      · simp [← h]
      · exact (div_le_one h).mpr bound)

theorem sample_atom {A : Type} [Fintype A] (q : ℝ) (mass : A → ℝ)
    (pos : ∀ a, 0 ≤ mass a) (bound : ∑ a, mass a ≤ q) (a : A) :
    q * ((sample q mass pos bound) (some a)).toReal = mass a := by
  rw [sample,finishLaw_some]
  by_cases h : q = 0
  · have ha := Finset.single_le_sum (f := mass) (fun i _ => pos i) (Finset.mem_univ a)
    linarith [pos a,show q * (mass a/q) = 0 by simp [h]]
  · field_simp

def proceed {A B : Type} (p : PMF (Option A)) (next : A → PMF (Option B)) : PMF (Option B) :=
  p.bind fun a => a.elim (PMF.pure none) next

private theorem sample_proceed {A B : Type} [Fintype A] (q : ℝ) (mass : A → ℝ)
    (pos : ∀ a, 0 ≤ mass a) (bound : ∑ a, mass a ≤ q) (next : A → PMF (Option B)) (y : B) :
    q * ((proceed (sample q mass pos bound) next) (some y)).toReal =
      ∑ a, mass a * (next a (some y)).toReal := by
  rw [proceed,OwfCommit.HeavyTransfer.bind_toReal,Fintype.sum_option]
  simp only [Option.elim_none,Option.elim_some,PMF.pure_apply,reduceCtorEq,ite_false,
    ENNReal.toReal_zero,mul_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc,sample_atom]

/-- Measure the computational basis and apply a partial classical decoder. -/
def basis {A B : Type} [Fintype A] (ψ : State A) (decode : A → Option B) : PMF (Option B) :=
  proceed (sample (‖ψ‖^2) (fun i => ‖ψ i‖^2) (fun _ => sq_nonneg _)
    (EuclideanSpace.norm_sq_eq ψ).ge) (fun i => PMF.pure (decode i))

theorem basis_atom {A B : Type} [Fintype A] (ψ : State A) (decode : A → Option B) (y : B) :
    ‖ψ‖^2 * ((basis ψ decode) (some y)).toReal = eventMass (fun i => decode i = some y) ψ := by
  rw [basis,sample_proceed]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : decode i = some y <;> simp [PMF.pure_apply,h,eq_comm]

variable (b : SourceTerminalBranch)
private abbrev projected (r : TerminalRecord b) := recordState b.experiment.first b.experiment.observation r b.state

def read (r : TerminalRecord b) (ψ : State (Fin b.inputs)) : PMF (Option (Fin b.witnesses)) :=
  if r.valid = true then
    if b.experiment.label r.index = b.target then basis ψ (fun i => some (b.experiment.first i).witness)
    else basis (b.experiment.resume r ψ) (fun o =>
      if (b.experiment.last o).valid = true ∧ b.experiment.label (b.experiment.last o).index = b.target
      then some (b.experiment.last o).witness else none)
  else PMF.pure none

theorem read_atom (r : TerminalRecord b) (ψ : State (Fin b.inputs)) (w : Fin b.witnesses) :
    ‖ψ‖^2 * (read b r ψ (some w)).toReal = returnRow b r ψ w := by
  by_cases valid : r.valid = true
  · by_cases match₁ : b.experiment.label r.index = b.target
    · simpa only [read,returnRow,valid,match₁,ite_true,Option.some.injEq] using
        basis_atom ψ (fun i => some (b.experiment.first i).witness) w
    · simp only [read,returnRow,valid,match₁,ite_true,ite_false]
      rw [← (b.experiment.resume r).norm_map ψ,basis_atom]
      apply congrArg (fun test => eventMass test (b.experiment.resume r ψ))
      funext o
      by_cases ok : (b.experiment.last o).valid = true ∧ b.experiment.label (b.experiment.last o).index = b.target <;>
        simp [OwfCommit.NativeSourceInversion.lastMatch,ok]
  · simp [read,returnRow,valid,PMF.pure_apply]

/-- Measure the coarse record before deciding which witness to open. -/
def terminal : PMF (Option (Fin b.witnesses)) :=
  proceed (sample (‖b.state‖^2) (fun r => ‖projected b r‖^2) (fun _ => sq_nonneg _)
    (OwfCommit.NativeSourceInversion.record_trace b).le) (fun r => read b r (projected b r))

theorem terminal_atom (w : Fin b.witnesses) :
    ‖b.state‖^2 * (terminal b (some w)).toReal = returned b w := by
  rw [terminal,sample_proceed]
  exact Finset.sum_congr rfl fun r _ => read_atom ..

/-- On a completed history, measure the terminal and decode its witness.
The prefix prepares the history before either terminal measurement. -/
def execute {Y : Type} (D : DecodedFamily Y) : PMF (Option Y) :=
  proceed (sample 1 (fun j => (D.terminal.branch j).weight * ‖(D.terminal.branch j).state‖^2)
    (fun j => mul_nonneg (D.terminal.branch j).weight_nonneg (sq_nonneg _)) D.terminal.subnormalized)
    (fun j => proceed (terminal (D.terminal.branch j)) (fun w => PMF.pure (some (D.decode j w))))

private theorem proceed_pure {A B : Type} [Fintype A] (p : PMF (Option A)) (decode : A → B) (y : B) :
    (proceed p (fun a => PMF.pure (some (decode a))) (some y)).toReal =
      ∑ a, if decode a = y then (p (some a)).toReal else 0 := by
  rw [proceed,OwfCommit.HeavyTransfer.bind_toReal,Fintype.sum_option]
  simp only [Option.elim_none,Option.elim_some,PMF.pure_apply,reduceCtorEq,ite_false,ENNReal.toReal_zero,
    mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : decode a = y
  · simp [h]
  · simp [h,Ne.symm h]

theorem execute_atom {Y : Type} (D : DecodedFamily Y) [Fintype Y] (y : Y) :
    (execute D (some y)).toReal = D.mass y := by
  rw [execute,← one_mul ((proceed _ _ (some y)).toReal),sample_proceed]
  apply Finset.sum_congr rfl
  intro j _
  rw [proceed_pure,mul_assoc,Finset.mul_sum]
  apply congrArg ((D.terminal.branch j).weight * ·)
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : D.decode j w = y <;> simp [h,terminal_atom]

/-- Reading just the preimage coordinate of the joint terminal measurement
has the exact completed law used in the public inversion bound. -/
theorem preimage_law {n d range : ℕ} {f : Bits n → Bits d} {fp : Fingerprints d range}
    {heavy tagOk : Bits d → Prop} (D : TargetReadout f fp heavy tagOk) :
    proceed (execute D.measured) (fun x => PMF.pure (some x.1)) =
      finishLaw D.preimageMass D.preimageMass_nonneg D.preimageMass_total := by
  apply OwfCommit.HeavyWitnessInstrument.option_pmf_ext
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [proceed_pure,finishLaw_some,Fintype.sum_prod_type]
  simp only [execute_atom]
  classical
  simp [TargetReadout.preimageMass]

end
end OwfCommit.CHVTerminalRead
