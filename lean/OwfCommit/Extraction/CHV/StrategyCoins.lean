import OwfCommit.Extraction.CHV.UniformTarget
import OwfCommit.Binding.Reduction.UniformCollision
import OwfCommit.Arguments.Permutations.PermutationSampling

/-! Bounded fair-bit selection of the CHV strategy index. Padding aborts
before the first rewinding query. This loses at most a factor two even for
an arbitrarily small extraction probability. -/
namespace OwfCommit.CHVStrategyCoins
open ProverInstruments HeavyParentInstrument PendingSelection UniformCollision
open OperationalPooledCHV PublicHashKey CHVPrefixExecution CHVUniformTarget
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule

def choose {A : Type} {dim strategies : ℕ} (branch : Fin strategies → Program (Option A) dim) :
    Program (Option A) dim :=
  (slotCoins dim (Nat.clog 2 strategies)).continueWith fun p =>
    (decodePosition strategies p).elim (Program.pure none dim) branch

theorem choose_run {A : Type} {dim strategies : ℕ} (branch : Fin strategies → Program (Option A) dim)
    (ρ : State dim) : (choose branch).run ρ =
      paddedTrial (none,ρ) (fun s => (branch s).run ρ) := by
  rw [choose,Program.run_continueWith,slotCoins_law,paddedTrial,select_uniform,PMF.bind_map,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext p
  cases h : decodePosition strategies p <;> simp [h,Program.run_pure]

private theorem padded_bind {A B : Type} {strategies : ℕ} (a : A) (p : Fin strategies → PMF A)
    (f : A → PMF B) (b : B) (pad : f a = PMF.pure b) :
    (paddedTrial a p).bind f = paddedTrial b (fun i => (p i).bind f) := by
  rw [paddedTrial,paddedTrial,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext i
  cases i <;> simp [pad,PMF.pure_bind]

private theorem bind_padded {A B : Type} {strategies : ℕ} (p : PMF A) (b : B)
    (branches : A → Fin strategies → PMF B) :
    (p.bind fun a => paddedTrial b (branches a)) =
      paddedTrial b (fun i => p.bind (fun a => branches a i)) := by
  unfold paddedTrial
  rw [PMF.bind_comm p (select strategies)]
  apply congrArg (PMF.bind _)
  funext i
  cases i <;> simp

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))
local notation "Y₀" => Bits (TreeSourceExtraction.labelWidth n (d n))
variable {α : ℕ} (K : Fin (α+1) → BinaryQueries (contexts := contexts) X)

def selectStrategy : BinaryQueries (contexts := contexts) X := fun θ y pick q =>
  choose (fun i => K i θ y pick q)

private theorem padded_const {A : Type} (pad : A) (count : ℕ) :
    paddedTrial pad (fun _ : Fin count => PMF.pure pad) = PMF.pure pad := by
  unfold paddedTrial
  convert PMF.bind_const (select count) (PMF.pure pad) using 2
  funext i
  cases i <;> rfl

theorem output_eq (θ : Fin contexts) (y : Y₀) :
    outputLaw X c j context (selectStrategy X K) θ y =
      paddedTrial none (fun i => outputLaw X c j context (K i) θ y) := by
  unfold outputLaw
  rw [← bind_padded]
  apply congrArg (PMF.bind _)
  funext o
  rcases o with ⟨_ | ⟨pick,_ | ⟨t,ctrl,mem⟩⟩,ρ⟩
  · exact (padded_const _ _).symm
  · exact (padded_const _ _).symm
  · dsimp only [selectStrategy]
    rw [choose_run]
    apply padded_bind
    simp [CHVQueryStrategy.pairedAtStop,CHVJointOracle.labels,Program.run_pure,PMF.pure_map]

theorem test_eq (θ : Fin contexts) (y : Y₀) :
    test X c j context (selectStrategy X K) θ y =
      paddedTrial false (fun i => test X c j context (K i) θ y) := by
  unfold test returned
  rw [output_eq,paddedTrial_map,paddedTrial_map]
  rfl

def trial (i : Fin (α+1)) : PMF Bool :=
  context.bind fun θ => (PMF.uniformOfFintype Y₀).bind (test X c j context (K i) θ)

theorem mixture :
    (context.bind fun θ => (PMF.uniformOfFintype Y₀).bind (test X c j context (selectStrategy X K) θ)) =
      paddedTrial false (trial X c j context K) := by
  change (context.bind fun θ => (PMF.uniformOfFintype Y₀).bind (fun y =>
    test X c j context (selectStrategy X K) θ y)) = _
  simp_rw [test_eq]
  simp only [bind_padded]
  rfl

open private OwfCommit.PermutationSampling.padded_le_twice from OwfCommit.Arguments.Permutations.PermutationSampling

/-- Compare directly with the ideal uniform choice used in Construction 4.8.
No additive sampler error or amplification hypothesis is needed. -/
theorem uniform_le :
    (((PMF.uniformOfFintype (Fin (α+1))).bind (trial X c j context K)) true).toReal ≤
      2 * successProbability X c j context (selectStrategy X K) := by
  rw [successProbability,mixture]
  let p := trial X c j context K
  have exactMass := paddedTrial_mass false true (by decide) p
  have width : (padded (α+1) : ℝ) ≤ 2 * (α+1 : ℕ) := by
    exact_mod_cast (OwfCommit.PermutationSampling.padded_le_twice (N := α+1) (by omega))
  have size : (0:ℝ) < (α+1 : ℕ) := by positivity
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum
    (fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ i) (PMF.apply_ne_top _ true))]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,← Finset.mul_sum]
  change ((α+1:ℕ):ℝ)⁻¹ * (∑ i, (p i true).toReal) ≤ 2 * _
  rw [exactMass,← div_eq_inv_mul]
  apply (div_le_iff₀ size).mpr
  calc
    _ ≤ (2 * (α+1 : ℕ)) * (paddedTrial false p true).toReal :=
      mul_le_mul_of_nonneg_right width ENNReal.toReal_nonneg
    _ = _ := by ring

open private OwfCommit.FixedCHVEndpoint.extractionDenominator from OwfCommit.Extraction.CHV.FixedCHVEndpoint

/-- The fixed fair-bit implementation is an endpoint for the public
compiler whenever the ideal uniform strategy satisfies the external bound. -/
def endpoint (C : ℕ+) (ε : ℝ)
    (bound : 0 < ε → ε < honest X c j context →
      ε^2 / OwfCommit.FixedCHVEndpoint.extractionDenominator (d := d) (n := n) C ≤
        (((PMF.uniformOfFintype (Fin (α+1))).bind (trial X c j context K)) true).toReal) :
    NativeCHVCompiler.Endpoint X (2*C) ε c j :=
  CHVUniformTarget.endpoint X c j context (selectStrategy X K) (2*C) ε fun pos reached => by
    have h := (bound pos reached).trans (uniform_le X c j context K)
    have den : OwfCommit.FixedCHVEndpoint.extractionDenominator (d := d) (n := n) (2*C) =
        2 * OwfCommit.FixedCHVEndpoint.extractionDenominator (d := d) (n := n) C := by
      unfold OwfCommit.FixedCHVEndpoint.extractionDenominator
      simp only [PNat.mul_coe,Nat.cast_mul]
      push_cast
      ring
    rw [den,mul_comm (2:ℝ),← div_div]
    linarith

end
end OwfCommit.CHVStrategyCoins
