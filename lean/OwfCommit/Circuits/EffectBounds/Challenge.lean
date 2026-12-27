import OwfCommit.Circuits.EffectBounds.Branch
import OwfCommit.OneWayness.InverterTapeTheorem

/-! Push the row precision through the actual seeded experiment, the
selected preparation, and the terminal witness test, without conditioning
on a successful or valid report. -/
namespace OwfCommit.EffectBound

open ClassicalInteraction Matrix ProverInstruments HeavyParentInstrument
open PublicHashKey OperationalPooledCHV CHVPrefixExecution CHVUniformTarget
open CHVQueryStrategy CHVStrategyCoins CHVJointOracle InverterInstrument
open InverterTapeTheorem SourceStopExecution
open scoped Classical MatrixOrder ComplexOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1800
attribute [local irreducible] ProtocolGrid.schedule

open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open private OwfCommit.CHVIdealStrategy.targetFor from OwfCommit.Extraction.CHV.IdealStrategy
open private OwfCommit.CHVPaperEndpoint.q_pos OwfCommit.CHVPaperEndpoint.eta_le
  from OwfCommit.Extraction.CHV.PaperEndpoint

section Test
variable {W : Type} {d : ℕ} {ε : ℝ}

def indicator (test : W → Bool) (x : W) : Operator d := if test x then 1 else 0

theorem labels_score (S : Program W d) (ρ : State d) (test : W → Bool) :
    (((labels S ρ).map test) true).toReal =
      (pull S (indicator test) * ρ.density).trace.re := by
  rw [labels,Program.run_labels,PMF.map_comp,PMF.map_apply,tsum_fintype,ENNReal.toReal_sum,
    pull_trace,Complex.re_sum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [SourceRootReadout.branchOperator,← Quantum.posterior_weight]
    cases h : test (S.report a) <;>
      simp [Function.comp,indicator,h, Matrix.trace_smul,(Quantum.posterior S.instrument ρ a).normalized]
  · intro a _
    split
    · exact (Quantum.law S.instrument ρ).apply_ne_top a
    · simp

private theorem positive_pair {A ρ : Operator d} (ha : A.PosSemidef) (hp : ρ.PosSemidef) :
    0 ≤ (A * ρ).trace.re := by
  have sq : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [(CFC.sqrt_nonneg A).posSemidef.1,CFC.sqrt_mul_sqrt_self _ ha.nonneg]
  rw [← sq,← Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hp.mul_mul_conjTranspose_same _).trace_nonneg).1

theorem Near.score {S T : Program (Option W) d} (h : Near S T ε)
    (ρ : State d) (test : Option W → Bool) (reject : test none = false) :
    (((labels S ρ).map test) true).toReal ≤ (((labels T ρ).map test) true).toReal + ε := by
  rw [labels_score,labels_score]
  have bound := h (indicator test) (by simp [indicator,reject])
    (fun x => by unfold indicator; split <;> simp)
    (fun x => by unfold indicator; split <;> simp)
  have a := positive_pair (Matrix.le_iff.mp bound) ρ.positive
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    ρ.normalized, Complex.sub_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at a
  linarith

end Test

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))
  {ε : ℝ}

local notation "m₀" => TreeSourceExtraction.pivots n (d n)
local notation "k₀" => ThresholdParameters.output n 0
local notation "q₀" => TreeSourceExtraction.labelWidth n (d n)
local notation "N₀" => X.recorder.circuit

theorem near_prefix {A B : Queries X c j context} (hε : 0 ≤ ε)
    (h : ∀ v p q, Near (A v p q) (B v p q) ε) (v) :
    Near (prefixProgram X c j context A v) (prefixProgram X c j context B v) ε := by
  unfold prefixProgram
  apply near_after
  rintro (_ | ⟨p,_ | ⟨t,ctrl,memory⟩⟩)
  · exact Near.refl _ hε
  · exact Near.refl _ hε
  · exact (h v p (t,ctrl)).map (fun o => (p,memory,o))

theorem near_challenge {A B : Queries X c j context} (hε : 0 ≤ ε)
    (h : ∀ v p q, Near (A v p q) (B v p q) ε) (y : Bits (d n)) :
    Near (challenge X c j context A y) (challenge X c j context B y) ε := by
  unfold challenge
  apply near_after
  intro θ
  unfold challengeAt
  apply near_after
  intro s
  let v := (⟨θ,s,(Schedule (normal := normal) c j context).label θ s y⟩ :
    (Schedule (normal := normal) c j context).Context)
  exact ((near_prefix X c j context hε h v).thenSame (terminal X c j context v) rfl).map Prod.fst

abbrev RowFamily := Pick X → Nodes (Coord X) (N₀).memory

/-- The exact nodes of the paper, using the width of the original label. -/
def idealRows (cfg : CHVDiscreteCut.Parameters) : RowFamily X := fun pick =>
  CHVFullSpaceNode.nativeNode X c j pick ((cfg.coin : ℝ) / q₀)
    (div_pos cfg.positive_real (OwfCommit.CHVPaperEndpoint.q_pos normal))
    (OwfCommit.CHVPaperEndpoint.eta_le cfg.coin cfg.positive_real cfg.half_real normal)

/-- The branch at the same public stop, with an arbitrary row implementation. -/
def rowsAtDepth (rows : RowFamily X) (cut : Fin (m₀+1)) (s : Fin (cut.val+1)) :
    BinaryQueries (contexts := contexts) X := fun _ y pick q =>
  OwfCommit.CHVSourceInput.reportMap
    (CHVIdealStrategy.branch (rows pick) cut.val (k₀+(m₀-cut.val)) 0 s
      (OwfCommit.CHVIdealStrategy.targetFor cut y) q)
    (Option.map fun out => ⟨cut,out⟩)

def runQueries (rows : RowFamily X) (cut : Fin (m₀+1)) : Queries X c j context :=
  queries X c j context (adapt X c j context
    (selectStrategy X (rowsAtDepth (contexts := contexts) X rows cut)))

theorem near_queries {A B : RowFamily X} (cut : Fin (m₀+1)) (hε : 0 ≤ ε)
    (h : ∀ p, NodesNear (A p) (B p) ε) (v p q) :
    Near (runQueries X c j context A cut v p q) (runQueries X c j context B cut v p q)
      (cut.val * ε) := by
  unfold runQueries queries
  apply Near.thenSame _ (tail X c j p) rfl
  unfold adapt selectStrategy
  apply near_choose _ (by positivity)
  intro i
  unfold rowsAtDepth
  apply Near.map
  exact (h p).branch_near hε _ _ _ _ _ _

def runChallenge (rows : RowFamily X) (cut : Fin (m₀+1)) (y : Bits (d n)) :=
  challenge X c j context (runQueries X c j context rows cut) y

theorem near_runChallenge {A B : RowFamily X} (cut : Fin (m₀+1)) (hε : 0 ≤ ε)
    (h : ∀ p, NodesNear (A p) (B p) ε) (y : Bits (d n)) :
    Near (runChallenge X c j context A cut y) (runChallenge X c j context B cut y)
      (cut.val * ε) :=
  near_challenge X c j context (by positivity) (near_queries X c j context cut hε h) y

theorem challenge_success {A B : RowFamily X} (cut : Fin (m₀+1)) (hε : 0 ≤ ε)
    (h : ∀ p, NodesNear (A p) (B p) ε) (y : Bits (d n)) :
    success (f n) y (labels (runChallenge X c j context A cut y) (N₀).initial) ≤
    success (f n) y (labels (runChallenge X c j context B cut y) (N₀).initial) + cut.val * ε :=
  (near_runChallenge X c j context cut hε h y).score (N₀).initial (accepts (f n) y) rfl

end
end OwfCommit.EffectBound
