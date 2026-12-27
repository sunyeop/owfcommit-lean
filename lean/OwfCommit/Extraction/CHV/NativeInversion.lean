import OwfCommit.Extraction.CHV.PrefixExecution
import OwfCommit.Extraction.CHV.DecodedOracle
import OwfCommit.Extraction.CHV.MeasuredTransfer

/-! The two pre-output experiments run the same external query strategy.
In the modified experiment the native terminal circuit returns its own
preimage and current fingerprint seed. -/
namespace OwfCommit.CHVNativeInversion

open NativeSenderOpening PublicHashKey OperationalPooledCHV PrivateStopping
open InteractiveHashing NativeIHSource ProverInstruments HeavyParentInstrument
open CHVPrefixExecution CHVLastStep CHVMeasuredTransfer
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.FixedCHVEndpoint.extractionDenominator from OwfCommit.Extraction.CHV.FixedCHVEndpoint

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))
  (K : Queries X c j context)
  (v : (Schedule (normal := normal) c j context).Context)

local notation "N₀" => X.recorder.circuit
local notation "fp" => (TreeSourceExtraction.fingerprints (d n) b)
local notation "P₀" => (OperationalPooledCHV.program X c j context)
local notation "S" => (Schedule (normal := normal) c j context)
local instance : Nonempty (Fin (fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ TreeSourceExtraction.fingerprintBits (d n) b; positivity⟩⟩

def after : Option (Frame X c) × State (N₀).memory → PMF (Option (Bits n × Fin (fp).experiment.seeds))
  | (none,_) => PMF.pure none
  | (some (pick,mem,τ,q),σ) =>
    CHVJointOracle.labels (CHVDecodedOracle.program X c j context v pick τ mem (some q)) σ

def joint := (distribution X c j context K v).bind (after X c j context v)

/-- Compare scores after the same complete pre-output execution. The
external algorithm can influence this intermediate state through every
query and rewind, but the native output circuits are fixed. -/
theorem observed_le :
    observed X c j context K v ≤
      (mass (joint X c j context K v) (CHVMeasuredTransfer.test (P := S) (F := fp) (f := f n) v)).toReal := by
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  have compare : mass ((distribution X c j context K v).bind (observedAfter X c j context v)) id ≤
      mass (joint X c j context K v) (CHVMeasuredTransfer.test (P := S) (F := fp) (f := f n) v) := by
    apply bind_le
    intro a _
    rcases a with ⟨_ | ⟨pick,mem,τ,q⟩,σ⟩
    · simp [observedAfter,after,mass,CHVMeasuredTransfer.test]
    · simp only [observedAfter,after,mass,PMF.map_id]
      apply (CHVDecodedOracle.success_le X c j context v pick τ mem (some q) σ).trans
      apply mass_mono
      intro out _ success
      rcases out with _ | ⟨x,g⟩
      · cases success
      · exact decide_eq_true (of_decide_eq_true success).1
  simpa only [mass,PMF.map_id] using compare

private theorem same_seed (x : Bits n) (g h : Fin (fp).experiment.seeds) :
    joint X c j context K v (some (x,h)) = joint X c j context K v (some (x,g)) := by
  rw [joint,PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  rintro ⟨_ | ⟨pick,mem,τ,q⟩,σ⟩
  · simp [after,PMF.pure_apply]
  · apply congrArg (_ * ·)
    dsimp only [after]
    erw [CHVDecodedOracle.fresh_atom X c j context v pick τ mem (some q) σ x h,
      CHVDecodedOracle.fresh_atom X c j context v pick τ mem (some q) σ x g]
    simp only [PMF.uniformOfFintype_apply]

/-- Both conditions come from the native returned program even on a
rewound sender register. Nothing about the external strategy's success
or about a preimage is used here. -/
def output : Output S fp (f n) where
  joint := joint X c j context K
  fresh v x g := by
    have factor := seed_product (joint X c j context K v) x g (same_seed X c j context K v x g)
    simpa [Fintype.card_fin,Nat.cast_pow,TreeSourceExtraction.fingerprints] using factor
  verified v x positive := by
    have seen := (PMF.mem_support_iff _ _).mpr (fun z => by rw [z] at positive; exact (lt_irrefl _ positive))
    obtain ⟨out,live,reported⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases out with _ | ⟨x',g⟩
    · cases reported
    · have same : x' = x := Option.some.inj reported
      subst x'
      obtain ⟨⟨_ | ⟨pick,mem,τ,q⟩,σ⟩,_,hit⟩ :=
        (PMF.mem_support_bind_iff _ _ _).mp live
      · simp [after] at hit
      · exact CHVDecodedOracle.support_tag X c j context v pick τ mem (some q) σ x g hit

/-- Inverter on an actual OWF challenge. It runs the modified native
oracle with the public seed and the tag of that challenge. -/
def read := (transfer (output X c j context K)).inverterLaw

theorem observed_le_output : meanObserved X c j context K ≤ uniformScore (output X c j context K) := by
  apply Finset.sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ ((S).weight_nonneg v)
  rw [scored_probability]
  exact observed_le X c j context K v

theorem lower (constant : ℕ+) (ε : ℝ) (pos : 0 < ε) (reached : ε < X.recorder.pair c j)
    (ext : Extracts X c j context K constant ε) :
    ε^2 / HeavyPooledCHV.denominator (d := d) n constant - HeavyPooledCHV.fingerprintLoss b ≤
      (HeavyPooledInversion.experiment (f n) (read X c j context K) true).toReal := by
  let D := output X c j context K
  have bucket : 0 < TreeSourceExtraction.bucketBound n := by unfold TreeSourceExtraction.bucketBound; positivity
  have pair := ext pos (reached.trans_le (pair_le_score X c j context))
  have bound := div_le_div_of_nonneg_right (pair.trans (observed_le_output X c j context K)) bucket.le
  have conclusion := ((sub_le_sub_right bound (1 / ((2^b : ℕ) : ℝ))).trans (inversion D bucket)).trans_eq
    (transfer D).challengeSuccess_eq_game
  rw [div_div] at conclusion
  exact conclusion

end
end OwfCommit.CHVNativeInversion
