import OwfCommit.Extraction.SuccessBound.Events

/-! A public prefix constrains every successful report of the actual
native pair readout. The argument uses the realized continuation law,
including abort and arbitrary subnormalized input states. -/
namespace OwfCommit.ExtractionBoundSupport

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundEvents ExtractionBoundLabels ExtractionBoundDescendants
open CHVRelationGame CHVJointOutput PublicHashKey OperationalPooledCHV
open CHVQueryExecution CHVPhysicalTarget CHVPrefixExecution
open NativeIHSource CausalIH ProverInstruments
open scoped ENNReal
open private OwfCommit.CHVQueryExecution.completeTranscript from OwfCommit.Extraction.CHV.QueryExecution
open private OwfCommit.CHVOutputOracle.Control OwfCommit.CHVOutputOracle.Memory
  from OwfCommit.Extraction.CHV.OutputOracle
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

section Completion

variable {α β m k d seeds fingerprints indices sites estimates u padded T : ℕ} {Θ S : Type}
  (P : NativeIHSource.Program Θ S u m k T sites padded d estimates seeds indices fingerprints)
  (rounds : β + α = m) (p : PublicTranscript α (k+β))

def absent (r : Option (Report (Θ := Θ) (m := m) (k := k) (indices := indices)
    (seeds := seeds) (fingerprints := fingerprints) (d := d))) :=
  missing (relation P) (label rounds p) (encode P.index r)

theorem absent_none : absent P rounds p none = false := rfl

theorem absent_completed (τ : PublicTranscript β k)
    (r : Report (Θ := Θ) (m := m) (k := k) (indices := indices)
      (seeds := seeds) (fingerprints := fingerprints) (d := d))
    (hr : r.transcript = OwfCommit.CHVQueryExecution.completeTranscript rounds
      (appendTail β k α p τ)) :
    absent P rounds p (some r) = false := by
  rcases r with ⟨θ,t,_ | a,_ | ⟨b,obs⟩⟩ <;> try rfl
  change t = _ at hr
  subst t
  by_cases valid : (a.valid && b.valid) = true
  · have has : ∃ s z, matchesPair (label rounds p s) (label rounds p z)
        (encode P.index (some (⟨θ,OwfCommit.CHVQueryExecution.completeTranscript rounds
          (appendTail β k α p τ),some a,some (b,obs)⟩ : Report))) = true := by
      refine ⟨lookup τ (P.index a.index),lookup τ (P.index b.index),?_⟩
      simp only [matchesPair,encode,ite_eq_left valid,Option.any_some,decide_eq_true_eq,
        lookupIndex,lookup_completed,and_self]
    exact Bool.and_eq_false_iff.mpr (.inr (by simp [has]))
  · simp [absent,encode,valid,missing,wins]

theorem ready_zero [Nonempty (Fin seeds)] (control : P.Control) (τ : PublicTranscript β k)
    (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
      (indices := indices) P.format control.1) :
    expect (NativePairReadout.readReady P control
      (OwfCommit.CHVQueryExecution.completeTranscript rounds (appendTail β k α p τ)) B)
      (fun r => if absent P rounds p r then 1 else 0) ≤ 0 := by
  unfold NativePairReadout.readReady
  dsimp only
  rw [expect_map]
  apply expect_le_const
  rintro (_ | ⟨first,last⟩)
  · exact le_rfl
  · exact le_of_eq (ite_eq_right (Bool.eq_false_iff.mp (absent_completed P rounds p τ _ rfl)))

end Completion

attribute [local irreducible] ProtocolGrid.schedule

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))
  {contexts : ℕ} (context : PMF (Fin contexts)) (i : Fin contexts)

local notation "N₀" => X.recorder.circuit
local notation "P₀" => OperationalPooledCHV.program X c j context
local notation "m₀" => (TreeSourceExtraction.pivots n (D n))
local notation "k₀" => (ThresholdParameters.output n 0)
local notation "q₀" => (TreeSourceExtraction.labelWidth n (D n))
local notation "β₀" => (TreeSourceExtraction.pivots n (D n)-cut.val)
local notation "w₀" => (ThresholdParameters.output n 0 + (TreeSourceExtraction.pivots n (D n)-cut.val))
local notation "rounds₀" => (Nat.sub_add_cancel (Nat.le_of_lt_succ cut.isLt))


local instance : Nonempty (Fin (TreeSourceExtraction.fingerprints (D n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ TreeSourceExtraction.fingerprintBits (D n) b; positivity⟩⟩

theorem selected_zero
    (control : OwfCommit.CHVOutputOracle.Control (contexts := contexts) X)
    (memory : OwfCommit.CHVOutputOracle.Memory X c)
    {α β : ℕ} (rounds : β + α = m₀) (p : PublicTranscript α (k₀+β))
    (q : CHVWireOracle.Coordinate N₀) (ρ : State (N₀).memory) :
    ((CHVJointOracle.labels (selectedFinish X c j context control rounds memory (some (p,q))) ρ).map
      (absent P₀ rounds p)) true ≤ 0 := by
  rw [← expect_indicator, selectedFinish_law, expect_bind]
  apply expect_le_const
  rintro (_ | ⟨τ,t,c',σ⟩)
  · rw [expect_pure]
    exact le_rfl
  · rw [expect_bind]
    apply expect_le_const
    rintro (_ | B)
    · rw [expect_pure]
      exact le_rfl
    · exact ready_zero P₀ rounds p control τ B

open CHVGlobalPadding
attribute [local instance] nodeFintype
open private OwfCommit.CHVJointOutput.setupOutput from OwfCommit.Extraction.CHV.JointOutput
open private OwfCommit.CHVSetupBound.LiveSetup OwfCommit.CHVSetupBound.dimensionAt
  from OwfCommit.Extraction.CHV.SetupBound
open private OwfCommit.ExtractionBoundDescendants.directSum_le
  OwfCommit.ExtractionBoundDescendants.fromProgram_le from OwfCommit.Extraction.SuccessBound.Descendants

theorem setup_zero (τ : PublicTranscript cut.val w₀)
    (s : Option (OwfCommit.CHVSetupBound.LiveSetup X c)) :
    ∀ ρ : Operator (OwfCommit.CHVSetupBound.dimensionAt X c j cut s), ρ.PosSemidef →
      ((OwfCommit.CHVJointOutput.setupOutput X c j cut context i (encodeFrom 0 τ) s).coarse
        (absent P₀ rounds₀ τ) * ρ).trace.re ≤ 0 * ρ.trace.re := by
  rcases s with _ | ⟨pick,ctrl,memory⟩
  · rw [OwfCommit.CHVJointOutput.setupOutput]
    intro ρ _
    simp only [Measurement.coarse,Measurement.fromProgram,HeavyParentInstrument.Program.pure,
      absent_none,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,
      Matrix.trace_zero,Complex.zero_re,zero_mul,le_refl]
  · rw [OwfCommit.CHVJointOutput.setupOutput]
    apply OwfCommit.ExtractionBoundDescendants.directSum_le
    intro bank
    unfold pairedOutput CHVCutTerminal.stop
    cases hd : CHVStoppedHistory.decode (selectedRows X c j pick) bank (encodeFrom 0 τ) with
    | none =>
      rw [Option.map_none,CHVQueryStrategy.pairedAtStop]
      intro ρ _
      simp only [Measurement.coarse,Measurement.fromProgram,HeavyParentInstrument.Program.pure,
        absent_none,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,
        Matrix.trace_zero,Complex.zero_re,zero_mul,le_refl]
    | some p =>
      obtain ⟨path,_,wire,ht⟩ :=
        (CHVStoppedHistory.decode_some_iff (selectedRows X c j pick) bank _ _).mp hd
      have eq := congrArg (InteractiveHashing.decodeFrom cut.val w₀ 0) wire
      simp only [decodeFrom_encodeFrom,Option.some.injEq] at eq
      rw [← ht,Option.map_some,CHVQueryStrategy.pairedAtStop,eq]
      apply OwfCommit.ExtractionBoundDescendants.fromProgram_le
      intro σ
      have hz := selected_zero X c j context (i,pick) memory rounds₀ τ
        (path.final (selectedRows X c j pick)) σ
      rw [le_antisymm hz bot_le,ENNReal.toReal_zero]

/-- All winning native reports are accounted for by the ordered prefix
labels, even when the input contains coherent blocks at distinct setups. -/
theorem terminal_zero (τ : PublicTranscript cut.val w₀)
    (ρ : Operator (registerSize (selectedState X c j cut))) (pos : ρ.PosSemidef) :
    ExtractionBoundMass.score ((terminalOutput X c j cut context i (encodeFrom 0 τ)).coarse
      (absent P₀ rounds₀ τ)) ρ = 0 := by
  refine le_antisymm ?_ (ExtractionBoundMass.score_pos (ExtractionBoundTrace.coarse_pos _ _) pos)
  unfold terminalOutput ExtractionBoundMass.score
  refine le_trans ?_ (le_of_eq (zero_mul ρ.trace.re))
  apply OwfCommit.ExtractionBoundDescendants.directSum_le _ _ _ _ _ ρ pos
  intro path
  exact setup_zero X c j cut context i τ _

end
end OwfCommit.ExtractionBoundSupport
