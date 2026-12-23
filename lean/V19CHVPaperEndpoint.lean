import V19CHVStrategyCoins
import V19CHVFullSpaceNode
import V19CHVDiscreteCut

/-! Apply the independently uniform target game to the actual native
Rewind/Record branches. The only quantitative CHV input is the success
of the uniform mixture of these branches at the paper's cut. -/
namespace OwfCommit.V19CHVPaperEndpoint
open V19PublicKey V19OperationalPooledCHV V19CHVPrefixExecution V19CHVQueryStrategy
open V19CHVUniformTarget V19CHVIdealStrategy
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy
open private OwfCommit.V19FixedCHVEndpoint.extractionDenominator from V19FixedCHVEndpoint

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))
local notation "m₀" => (V19SourceExtraction.pivots n (d n))
local notation "k₀" => (V19Parameters.output n 0)
local notation "q₀" => (V19SourceExtraction.labelWidth n (d n))

theorem widths {n d : ℕ} (fit : V19Parameters.output n 0 < n) :
    0 < V19Parameters.output n 0 ∧ V19Parameters.output n 0 < V19SourceExtraction.labelWidth n d := by
  have lo := Nat.le_max_left 1680 (V19Parameters.depth n)
  have hn := Nat.le_max_left n d
  rw [V19SourceExtraction.labelWidth_eq n d fit]
  unfold V19Parameters.inputWidth
  constructor
  · unfold V19Parameters.output V19Parameters.k
    omega
  · omega

variable (B ε θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2)

private theorem q_pos (normal : (V19Grid.schedule I.wire f).normal n = true) : 0 < (q₀ : ℝ) := by
  exact_mod_cast lt_trans (widths (d := d n) ((V19Grid.normal_iff I.wire f n).mp normal)).1
    (widths (d := d n) ((V19Grid.normal_iff I.wire f n).mp normal)).2

include pos small in
private theorem eta_le (normal : (V19Grid.schedule I.wire f).normal n = true) : θ / q₀ ≤ 1/2 := by
  have h : 1 ≤ q₀ := by
    have := q_pos (I := I) (f := f) normal
    exact_mod_cast (show 1 ≤ q₀ by exact Nat.succ_le_of_lt (by exact_mod_cast this : 0 < q₀))
  exact (div_le_self pos.le (by exact_mod_cast h)).trans small

local notation "a₀" => (prefixDepth m₀ B ε)

/-- A fixed strategy receives only the original binary target. A single
record at the selected round may change the target used by later rewinds. -/
def atDepth (cut : Fin (m₀+1)) (s : Fin (cut.val+1)) : BinaryQueries (contexts := contexts) X := fun _ y pick q =>
  OwfCommit.V19CHVSourceInput.reportMap
    (branch (V19CHVFullSpaceNode.nativeNode X c j pick (θ/q₀) (div_pos pos (q_pos normal)) (eta_le θ pos small normal))
      cut.val (k₀+(m₀-cut.val)) 0 s (OwfCommit.V19CHVIdealStrategy.targetFor cut y) q)
    (Option.map fun out => ⟨cut,out⟩)

def atIndex (s : Fin ((a₀).val+1)) : BinaryQueries (contexts := contexts) X :=
  atDepth X c j θ pos small a₀ s

def originalProbability : ℝ :=
  (((PMF.uniformOfFintype (Fin ((a₀).val+1))).bind
    (V19CHVStrategyCoins.trial X c j context (atIndex X c j B ε θ pos small))) true).toReal

/-- Compile the full-space ideal branch instruments, measuring
the strategy with a bounded tape and scoring the original reported witness. -/
def endpoint (C : ℕ+)
    (chv : 0 < ε → ε < honest X c j context →
      ε^2 / OwfCommit.V19FixedCHVEndpoint.extractionDenominator (d := d) (n := n) C ≤
        originalProbability X c j context B ε θ pos small) : V19NativeCHVCompiler.Endpoint X (2*C) ε c j :=
  V19CHVStrategyCoins.endpoint X c j context (atIndex X c j B ε θ pos small) C ε chv

section Fixed
variable (cfg : V19CHVDiscreteCut.Parameters) (a : ℕ)
local notation "integerCut" => (V19CHVDiscreteCut.depth m₀ n a cfg.cutoff)

def fixedProbability : ℝ :=
  (((PMF.uniformOfFintype (Fin ((integerCut).val+1))).bind
    (V19CHVStrategyCoins.trial X c j context (atDepth X c j cfg.coin cfg.positive_real
      cfg.half_real integerCut))) true).toReal

theorem fixedProbability_eq :
    fixedProbability X c j context cfg a = originalProbability X c j context cfg.cutoff
      (inversePower n a / 2) cfg.coin cfg.positive_real cfg.half_real := by
  exact congrArg (fun cut : Fin (m₀+1) =>
    (((PMF.uniformOfFintype (Fin (cut.val+1))).bind (V19CHVStrategyCoins.trial X c j context
      (atDepth X c j cfg.coin cfg.positive_real cfg.half_real cut))) true).toReal)
    (V19CHVDiscreteCut.depth_eq m₀ n a cfg.cutoff)

def fixedEndpoint (C : ℕ+)
    (bound : inversePower n a / 2 < honest X c j context →
      (inversePower n a / 2)^2 / OwfCommit.V19FixedCHVEndpoint.extractionDenominator
        (d := d) (n := n) C ≤ fixedProbability X c j context cfg a) :
    V19NativeCHVCompiler.Endpoint X (2*C) (inversePower n a / 2) c j :=
  V19CHVStrategyCoins.endpoint X c j context
    (atDepth X c j cfg.coin cfg.positive_real cfg.half_real integerCut) C (inversePower n a / 2)
    (fun _ hit => bound hit)
end Fixed

end
end OwfCommit.V19CHVPaperEndpoint
