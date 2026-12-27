import OwfCommit.Arguments.Provers.ApproximatePrefix
import OwfCommit.Simulation.Implementation.ApproximateWord
import OwfCommit.Quantum.InstrumentDilation

/-! Accuracy of an initialized Stinespring word before measuring its
environment. A continuation effect can depend on the reported result. -/
namespace OwfCommit.MeasuredGateError

open Matrix ClassicalInteraction ProverInstruments OutputChannel RewindCircuit
open NPApproximatePrefix InverterGateError SimulatorCost
open scoped Classical ComplexOrder ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.RewindCircuit.extend_def OwfCommit.RewindCircuit.extend_pos
  OwfCommit.RewindCircuit.clm_add OwfCommit.RewindCircuit.trace_vectorized
  OwfCommit.RewindCircuit.initialize_adjoint_mul from OwfCommit.Simulation.RewindCircuit

private theorem extend_sub {d e : ℕ} (r : ℕ) (A B : Rect d e) :
    extend r (A - B) = extend r A - extend r B := by
  rw [OwfCommit.RewindCircuit.extend_def,map_sub,
    ← OwfCommit.RewindCircuit.extend_def,← OwfCommit.RewindCircuit.extend_def]

private theorem clm_sub {d e : ℕ} (A B : Rect d e) : clm (A - B) = clm A - clm B := by
  apply eq_sub_of_add_eq
  rw [← OwfCommit.RewindCircuit.clm_add,sub_add_cancel]

private theorem effect_contract {e : ℕ} (r : ℕ) (T : Effect e) : ‖clm (extend r T.op)‖ ≤ 1 := by
  change ‖extend r T.op‖ ≤ 1
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (OwfCommit.RewindCircuit.extend_pos T.pos).nonneg).mpr
  apply sub_nonneg.mp
  rw [← extend_one e r,← extend_sub]
  exact (OwfCommit.RewindCircuit.extend_pos T.comp).nonneg

private theorem norm_gram {d e : ℕ} (J : Rect d e) (isometry : Jᴴ * J = 1) : ‖J‖ ≤ 1 := by
  have sq := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [isometry] at sq
  have one : ‖(1 : Operator d)‖ ≤ (1 : ℝ) := by
    rw [← Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  simpa only [pow_two,one_mul,← sq] using one

/-- For any initialized isometry, Euclidean operator-norm error controls
every downstream normalized effect without a dimension factor. -/
theorem isometry_error {d e : ℕ} (A B : Rect d e) (iA : Aᴴ * A = 1) (iB : Bᴴ * B = 1)
    (ε : ℝ) (close : ‖A-B‖ ≤ ε) (ρ : State d) (T : Effect e) :
    |T.trace (A * ρ.density * Aᴴ) - T.trace (B * ρ.density * Bᴴ)| ≤ 2*ε := by
  let z := purify ρ.density ρ.positive
  let x := clm (extend d A) z
  let y := clm (extend d B) z
  let E := clm (extend d T.op)
  have hz : ‖z‖ = 1 := purify_norm _ _ ρ.normalized
  have unit (F : Rect d e) (iF : Fᴴ*F = 1) : ‖clm (extend d F) z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖clm (extend d F) (purify ρ.density ρ.positive)‖^2 = _
    rw [norm_purified_action,Matrix.trace_mul_cycle,iF,Matrix.one_mul,ρ.normalized]
    norm_num
  have dx : ‖x-y‖ ≤ ε := by
    change ‖clm (extend d A) z - clm (extend d B) z‖ ≤ _
    rw [← _root_.sub_apply,← clm_sub,← extend_sub]
    refine ((clm (extend d (A-B))).le_opNorm z).trans ?_
    rw [hz,mul_one]
    exact (SZKApproximateWord.norm_extend_le d _).trans close
  have born (F : Rect d e) :
      T.trace (F * ρ.density * Fᴴ) = (⟪clm (extend d F) z,E (clm (extend d F) z)⟫_ℂ).re := by
    dsimp only [Effect.trace,z,E,purify]
    rw [OwfCommit.RewindCircuit.trace_vectorized,sqrt_factor ρ.density ρ.positive]
  rw [born A,born B]
  exact (QuantumRewinding.abs_expectation_sub_le E (effect_contract d T) x y).trans (by
    rw [unit A iA,unit B iB,one_add_one_eq_two]
    exact mul_le_mul_of_nonneg_left dx (by norm_num))

def initialized {d e : ℕ} (J : Rect d e) (U : Matrix.unitaryGroup (Fin e) ℂ) : Rect d e :=
  U.val * J

theorem initialized_gram {d e : ℕ} (J : Rect d e) (iJ : Jᴴ*J = 1)
    (U : Matrix.unitaryGroup (Fin e) ℂ) : (initialized J U)ᴴ * initialized J U = 1 := by
  rw [initialized,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,
    show U.valᴴ*U.val = 1 from Unitary.coe_star_mul_self U,Matrix.one_mul,iJ]

theorem initialized_error {d e : ℕ} (J : Rect d e) (iJ : Jᴴ*J = 1)
    (U V : Matrix.unitaryGroup (Fin e) ℂ) {ε : ℝ} (close : ‖U.val-V.val‖ ≤ ε) :
    ‖initialized J U - initialized J V‖ ≤ ε := by
  rw [initialized,initialized,← Matrix.sub_mul]
  change ‖clm ((U.val - V.val) * J)‖ ≤ ε
  rw [clm_mul]
  have bound : ‖clm (U.val-V.val)‖ ≤ ε := close
  exact ((clm (U.val-V.val)).opNorm_comp_le (clm J)).trans
    ((mul_le_mul_of_nonneg_left (show ‖clm J‖ ≤ 1 from norm_gram J iJ) (norm_nonneg _)).trans
    (by simpa only [mul_one] using bound))

def wordUnitary {G : GateSet} {w : ℕ} (word : List (Step G w)) : Matrix.unitaryGroup (Fin w) ℂ :=
  ⟨run word,Matrix.mem_unitaryGroup_iff.mpr (run_unitary word)⟩

section Measured

variable {d : ℕ} (e w : ℕ)

private abbrev drop := OutputChannel.discard e w

private theorem slices_complete : (∑ i : Fin w, ((drop e w).kraus i)ᴴ * (drop e w).kraus i) = 1 :=
  (drop e w).complete

def kraus (F : Rect d (e*w)) (i : Fin w) : Rect d e := (drop e w).kraus i * F

private theorem kraus_complete (F : Rect d (e*w)) (iF : Fᴴ*F = 1) :
    (∑ i, (kraus e w F i)ᴴ * kraus e w F i) = 1 := by
  simp only [kraus,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc ((drop e w).kraus _)ᴴ,← Matrix.sum_mul]
  rw [slices_complete,Matrix.one_mul,iF]

/-- Execute and discard the environment, with the actual rectangular
Kraus slices of the supplied isometry. -/
def channel (F : Rect d (e*w)) (iF : Fᴴ*F = 1) : Channel d e where
  rank := w
  kraus := kraus e w F
  complete := kraus_complete e w F iF

theorem channel_apply (F : Rect d (e*w)) (iF : Fᴴ*F = 1) (ρ : Operator d) :
    (channel e w F iF).apply ρ = (drop e w).apply (F * ρ * Fᴴ) := by
  simp only [channel,kraus,Channel.apply,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rfl

private def recordEffect (future : Fin w → Effect e) : Effect (e*w) where
  op := ∑ i, ((drop e w).kraus i)ᴴ * (future i).op * (drop e w).kraus i
  pos := Matrix.posSemidef_sum _ fun i _ => (future i).pos.conjTranspose_mul_mul_same _
  comp := by
    have eq : (∑ i, ((drop e w).kraus i)ᴴ * (1-(future i).op) * (drop e w).kraus i) =
        1 - ∑ i, ((drop e w).kraus i)ᴴ * (future i).op * (drop e w).kraus i := by
      simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib]
      exact congrArg (fun X : Operator (e*w) =>
        X - ∑ i : Fin w, ((drop e w).kraus i)ᴴ * (future i).op * (drop e w).kraus i) (slices_complete e w)
    rw [← eq]
    exact Matrix.posSemidef_sum _ fun i _ => (future i).comp.conjTranspose_mul_mul_same _

private theorem record_trace (future : Fin w → Effect e) (F : Rect d (e*w)) (ρ : Operator d) :
    (recordEffect e w future).trace (F*ρ*Fᴴ) = ∑ i, (future i).trace ((kraus e w F i)*ρ*(kraus e w F i)ᴴ) := by
  simp only [recordEffect,Effect.trace,kraus,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum,
    Matrix.conjTranspose_mul]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Matrix.mul_assoc] using congrArg Complex.re
    (Matrix.trace_mul_cycle ((future i).op * (drop e w).kraus i) (F*ρ*Fᴴ) ((drop e w).kraus i)ᴴ).symm

end Measured

section Sender

variable {C : Type} {d w : ℕ}

/-- Measure every environment index and keep the conditional private
quantum state. Several indices may report the same public information. -/
def action (F : Rect d (d*w)) (iF : Fᴴ*F = 1) (report : Fin w → Option (Message × C)) : Action C d where
  outcomes := w
  instrument := {
    rank := fun _ => 1
    kraus := fun i _ => kraus d w F i
    complete := by simpa using kraus_complete d w F iF }
  report := report

theorem action_trace (F : Rect d (d*w)) (iF : Fᴴ*F = 1) (report : Fin w → Option (Message × C))
    (ρ : State d) (future : Option (Message × C) → Effect d) :
    (pullback (action F iF report) future).trace ρ.density =
      (recordEffect d w (future ∘ report)).trace (F*ρ.density*Fᴴ) := by
  rw [pullback_trace,record_trace]
  apply Finset.sum_congr rfl
  intro i _
  simp [Action.branch,action,Function.comp_apply]

theorem action_error (A B : Rect d (d*w)) (iA : Aᴴ*A = 1) (iB : Bᴴ*B = 1)
    (report : Fin w → Option (Message × C)) (ε : ℝ) (close : ‖A-B‖ ≤ ε) :
    ActionError (action A iA report) (action B iB report) (2*ε) := by
  intro ρ future
  rw [action_trace,action_trace]
  exact isometry_error A B iA iB ε close ρ (recordEffect d w (future ∘ report))

end Sender

section ExistingSender

open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation

variable {C : Type} {d : ℕ} (A : Action C d)

local notation "I" => A.instrument
local notation "w" => InstrumentDilation.workspace I
local notation "Z" => InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank I)

def nativeReport (i : Fin w) : Option (Message × C) :=
  ((InstrumentDilation.index I).symm i).bind fun fine => A.report fine.1

private theorem original_slice (r : InstrumentDilation.Record I) :
    kraus d w (InstrumentDilation.embed I) (InstrumentDilation.index I r) =
      match r with
      | none => 0
      | some fine => (I).kraus fine.1 fine.2 := by
  ext i j : 1
  rw [kraus,OwfCommit.InstrumentDilation.discard_slice]
  change InstrumentDilation.embed I (InstrumentDilation.coordinate I (i,r)) j = _
  cases r with
  | none => exact InstrumentDilation.embed_coordinate I i j none
  | some o => exact InstrumentDilation.embed_coordinate I i j (some o)

theorem native_pullback (ρ : State d) (future : Option (Message × C) → Effect d) :
    (pullback A future).trace ρ.density =
    (pullback (action (InstrumentDilation.embed I) (InstrumentDilation.embed_isometry I) (nativeReport A)) future).trace
      ρ.density := by
  rw [pullback_trace,pullback_trace]
  let J := InstrumentDilation.embed I
  let value := fun i : Fin w => (future (nativeReport A i)).trace ((kraus d w J i)*ρ.density*(kraus d w J i)ᴴ)
  have expand : (∑ i, (future (A.report i)).trace (A.branch ρ i)) = ∑ i, value i := by
    rw [← (InstrumentDilation.index I).sum_comp value,Fintype.sum_option,Fintype.sum_sigma]
    simp only [value,J,original_slice,nativeReport,Equiv.symm_apply_apply,Option.bind_none,
      Matrix.zero_mul,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re,zero_add,Option.bind_some,
      Effect.trace,Action.branch,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  rw [expand]
  apply Finset.sum_congr rfl
  intro i _
  simp [value,J,action,Action.branch]

/-- Actual hardware action for the original report encoding. The reserved
blank environment label is reported as an abort if it is ever measured. -/
def actual (V : Matrix.unitaryGroup (Fin (d*w)) ℂ) : Action C d :=
  action (initialized Z V) (initialized_gram Z (OwfCommit.RewindCircuit.initialize_adjoint_mul ..) V)
    (nativeReport A)

/-- Compare a supplied initialized ideal unitary with the measured
implementation of the same native action. The ideal word must reproduce
the original Kraus-column isometry on the blank input. -/
theorem native_error (U V : Matrix.unitaryGroup (Fin (d*w)) ℂ) (ε : ℝ)
    (ideal : initialized Z U = InstrumentDilation.embed I) (close : ‖U.val-V.val‖ ≤ ε) :
    ActionError A (actual A V) (2*ε) := by
  intro ρ future
  rw [native_pullback A ρ future,action_trace,actual,action_trace,← ideal]
  have iZ : Zᴴ*Z = 1 := OwfCommit.RewindCircuit.initialize_adjoint_mul ..
  exact isometry_error _ _ (initialized_gram Z iZ U) (initialized_gram Z iZ V) ε
    (initialized_error Z iZ U V close) ρ (recordEffect d w (future ∘ nativeReport A))

theorem word_error {G H : GateSet} (S : SZKApproximateWord.Substitution G H (d*w))
    (word : List (Step G (d*w)))
    (ideal : initialized Z (wordUnitary word) = InstrumentDilation.embed I) :
    ActionError A (actual A (wordUnitary (S.decode word))) (2 * S.totalError word) := by
  apply native_error A (wordUnitary word) (wordUnitary (S.decode word)) _ ideal
  change ‖run word - run (S.decode word)‖ ≤ S.totalError word
  rw [norm_sub_rev]
  exact S.run_error word

end ExistingSender

section Preparation

variable {d : ℕ} (e w : ℕ)

/-- The prepared quantum output discards the environment, and can have
a different width from the input. -/
def preparedPair (A B : Rect d (e*w)) (iA : Aᴴ*A = 1) (iB : Bᴴ*B = 1)
    (ε : ℝ) (close : ‖A-B‖ ≤ ε) : PairedChannel d e where
  ideal := channel e w A iA
  actual := channel e w B iB
  error := 2*ε
  nonneg := mul_nonneg (by norm_num) ((norm_nonneg _).trans close)
  localError ρ := by
    let ideal := evolve (channel e w A iA) ρ
    let actual := evolve (channel e w B iB) ρ
    let view := InverterBornCode.stateView ideal actual
    have effect : view.traceDistance ≤ ENNReal.ofReal (2*ε) := by
      apply ReceiverViews.traceDistance_le_of_all_effects
      intro T pos comp
      rw [ReceiverViews.effectGap_eq_acceptanceDifference]
      change Operator e at T
      change ENNReal.ofReal |(T * (channel e w A iA).apply ρ.density).trace.re -
        (T * (channel e w B iB).apply ρ.density).trace.re| ≤ _
      rw [channel_apply,channel_apply,(drop e w).trace_dual,(drop e w).trace_dual]
      exact ENNReal.ofReal_le_ofReal (isometry_error A B iA iB ε close ρ
        ⟨(drop e w).pullback T,(drop e w).pullback_pos pos,(drop e w).pullback_complement_pos comp⟩)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top effect
    have nonneg : 0 ≤ 2*ε := mul_nonneg (by norm_num) ((norm_nonneg _).trans close)
    rwa [ENNReal.toReal_ofReal nonneg] at h

def preparedWord {G H : GateSet} (S : SZKApproximateWord.Substitution G H (e*w))
    (word : List (Step G (e*w))) (J : Rect d (e*w)) (iJ : Jᴴ*J = 1) : PairedChannel d e :=
  let U := wordUnitary word
  let V := wordUnitary (S.decode word)
  preparedPair e w (initialized J U) (initialized J V) (initialized_gram J iJ U) (initialized_gram J iJ V)
    (S.totalError word) (initialized_error J iJ U V (by
      change ‖run word - run (S.decode word)‖ ≤ _
      rw [norm_sub_rev]
      exact S.run_error word))

end Preparation

section Readout

variable {d w : ℕ}

/-- A binary instrument groups the actual measured environment indices
by the supplied classical bit. The private quantum output is preserved. -/
def binaryReadout (F : Rect d (d*w)) (iF : Fᴴ*F = 1) (flag : Fin w → Bool) : Instrument Bool d where
  rank _ := w
  kraus b i := if flag i = b then kraus d w F i else 0
  complete := by
    rw [Fintype.sum_bool,← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (kraus_complete d w F iF)
    intro i _
    cases flag i <;> simp

private def acceptEffect (d : ℕ) (result : Bool) : Effect d :=
  if result then ⟨1,Matrix.PosSemidef.one,by simpa using (Matrix.PosSemidef.zero : (0 : Operator d).PosSemidef)⟩
  else Effect.zero d

private theorem readout_trace (F : Rect d (d*w)) (iF : Fᴴ*F = 1) (flag : Fin w → Bool) (ρ : State d) :
    (NativeSenderOpening.readEffect (binaryReadout F iF flag) true * ρ.density).trace.re =
      (recordEffect d w (fun i => acceptEffect d (flag i))).trace (F*ρ.density*Fᴴ) := by
  rw [NativeSenderOpening.readEffect_trace,Complex.re_sum,record_trace]
  apply Finset.sum_congr rfl
  intro i _
  cases value : flag i <;> simp [binaryReadout,acceptEffect,Effect.zero,Effect.trace,value]

theorem readout_error (A B : Rect d (d*w)) (iA : Aᴴ*A = 1) (iB : Bᴴ*B = 1)
    (flag : Fin w → Bool) (ε : ℝ) (close : ‖A-B‖ ≤ ε) :
    NPApproximateOpening.ReadoutError (NativeSenderOpening.readEffect (binaryReadout A iA flag) true)
      (NativeSenderOpening.readEffect (binaryReadout B iB flag) true) (2*ε) := by
  intro ρ
  rw [readout_trace,readout_trace]
  exact isometry_error A B iA iB ε close ρ (recordEffect d w (fun i => acceptEffect d (flag i)))

theorem readout_word_error {G H : GateSet} (S : SZKApproximateWord.Substitution G H (d*w))
    (word : List (Step G (d*w))) (J : Rect d (d*w)) (iJ : Jᴴ*J = 1) (flag : Fin w → Bool) :
    let U := wordUnitary word
    let V := wordUnitary (S.decode word)
    NPApproximateOpening.ReadoutError
      (NativeSenderOpening.readEffect (binaryReadout (initialized J U) (initialized_gram J iJ U) flag) true)
      (NativeSenderOpening.readEffect (binaryReadout (initialized J V) (initialized_gram J iJ V) flag) true)
      (2*S.totalError word) := by
  dsimp only
  apply readout_error
  apply initialized_error J iJ
  change ‖run word - run (S.decode word)‖ ≤ _
  rw [norm_sub_rev]
  exact S.run_error word

end Readout

end
end OwfCommit.MeasuredGateError
