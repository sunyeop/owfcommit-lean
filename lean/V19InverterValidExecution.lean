import V19InverterTapeTheorem

/-! The public valid tapes are equivalent to actual copy pairs. The
native instrument on those tapes gives a measured preimage score. -/
namespace OwfCommit.V19InverterValidExecution

open Filter V19PublicKey V19NativeCHVCompiler NativeSenderOpening
open V19HeavyParentInstrument V19PooledInverterInstrument V19PooledInverterSynthesis
open V19PendingSelection V19InverterTapeTheorem ProverInstruments
open SourceStopExecution
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.V19PooledInverterSynthesis.split from V19PooledInverterSynthesis
open private OwfCommit.V19CHVJointOracle.labels_continue from V19CHVJointOracle
open private OwfCommit.V19InverterTapeTheorem.success_bind OwfCommit.V19InverterTapeTheorem.success_abort
  OwfCommit.V19InverterTapeTheorem.success_nonneg OwfCommit.V19InverterTapeTheorem.inversion_eq
  OwfCommit.V19InverterTapeTheorem.paperBound
  from V19InverterTapeTheorem

private def encodeRank {m : ℕ} (i : Fin m) : Bits (Nat.clog 2 m) :=
  (PermutationDecoder.binary _).symm ⟨i.val,i.isLt.trans_le (le_padded m)⟩

private theorem rank_encode {m : ℕ} (pos : 0 < m) (i : Fin m) :
    rank m pos (encodeRank i) = some i := by
  rw [rank_eq,encodeRank,Equiv.apply_symm_apply,decodePosition,dite_eq_left i.isLt]

private theorem encode_rank {m : ℕ} (pos : 0 < m) (t : Bits (Nat.clog 2 m)) (i : Fin m)
    (h : rank m pos t = some i) : encodeRank i = t := by
  rw [rank_eq,decodePosition] at h
  split at h
  · apply (PermutationDecoder.binary _).injective
    unfold encodeRank
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (congrArg Fin.val (Option.some.inj h)).symm
  · cases h

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

abbrev Copy (n : ℕ) := Component I f n × Repetition I f n

/-- Encode the genuine copy pair directly in the original padded tape. -/
def encode (n : ℕ) (p : Copy I f n) : Tape I f n :=
  (OwfCommit.V19PooledInverterSynthesis.split I f n).symm (encodeRank p.1,encodeRank p.2)

theorem decode_encode (n : ℕ) (p : Copy I f n) :
    decode I f n (encode I f n p) = some p := by
  rcases p with ⟨c,j⟩
  unfold decode encode
  rw [Equiv.apply_symm_apply]
  simp only [rank_encode,Option.bind_some,Option.map_some]

theorem encode_decode (n : ℕ) (tape : Tape I f n) (p : Copy I f n)
    (h : decode I f n tape = some p) : encode I f n p = tape := by
  let e := OwfCommit.V19PooledInverterSynthesis.split I f n
  obtain ⟨c,j⟩ := p
  unfold decode at h
  change ((rank _ (Nat.succ_pos _) (e tape).1).bind fun c =>
    (rank _ (Nat.succ_pos _) (e tape).2).map fun j => (c,j)) = some (c,j) at h
  cases first : rank _ (Nat.succ_pos _) (e tape).1 with
  | none => simp only [first,Option.bind_none,reduceCtorEq] at h
  | some c' =>
    cases second : rank _ (Nat.succ_pos _) (e tape).2 with
    | none => simp only [first,second,Option.bind_some,Option.map_none,reduceCtorEq] at h
    | some j' =>
      simp only [first,second,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      apply e.injective
      change e (e.symm (_, _)) = e tape
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (encode_rank _ _ _ first) (encode_rank _ _ _ second)

abbrev ValidTape (n : ℕ) := {t : Tape I f n // (decode I f n t).isSome}

/-- The live ranges carry exactly one original tape per copy pair. -/
def validEquiv (n : ℕ) : Copy I f n ≃ ValidTape I f n where
  toFun p := ⟨encode I f n p,by rw [decode_encode]; rfl⟩
  invFun t := (decode I f n t.val).get t.property
  left_inv p := by
    exact Option.some.inj ((Option.some_get (show (decode I f n (encode I f n p)).isSome by
      rw [decode_encode]; rfl)).trans (decode_encode I f n p))
  right_inv t := Subtype.ext (encode_decode I f n t.val _ (Option.some_get t.property).symm)

instance validTapeNonempty (n : ℕ) : Nonempty (ValidTape I f n) :=
  ⟨validEquiv I f n (0,0)⟩

theorem uniform_valid (n : ℕ) :
    (PMF.uniformOfFintype (Copy I f n)).map (validEquiv I f n) =
      PMF.uniformOfFintype (ValidTape I f n) :=
  PermutationDecoder.map_uniform _

private theorem success_paths {n m w : ℕ} (g : Bits n → Bits m) (y : Bits m)
    (P : Program (Option (Bits n)) w) (ρ : State w) :
    success g y (V19CHVJointOracle.labels P ρ) =
      ∑ a : P.Path, if accepts g y (P.report a) then (Quantum.law P.instrument ρ a).toReal else 0 := by
  unfold success V19CHVJointOracle.labels
  rw [Program.run_labels,PMF.map_comp,PMF.map_apply,tsum_fintype,
    ENNReal.toReal_sum (fun a _ => by split <;> simp [PMF.apply_ne_top])]
  apply Finset.sum_congr rfl
  intro a _
  cases h : accepts g y (P.report a) <;> simp [h]

variable {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+} (S : Family I f sign k a C)

/-- Use the compiler's fresh recorder register and the original
selected challenge instrument. The tape has no effect on the recorder. -/
def nativeCopies : PreparedCopies I f where
  dim := (native S).dim
  fresh := (native S).initial
  prepare _ := Program.pure () _
  copy := (native S).copy

theorem nativeCopies_readAt : (nativeCopies I f S).readAt = (native S).readAt := by
  funext n c j y
  unfold PreparedCopies.readAt PreparedCopies.localProgram Instruments.readAt nativeCopies
  rw [OwfCommit.V19CHVJointOracle.labels_continue,Program.run_pure,PMF.pure_bind]

theorem native_tape_dispatch (n : ℕ) (y : Bits (d n)) (p : Copy I f n) :
    V19CHVJointOracle.labels ((nativeCopies I f S).dispatch n y (encode I f n p)) ((native S).initial n) =
      (native S).readAt n p.1 p.2 y := by
  change V19CHVJointOracle.labels ((nativeCopies I f S).dispatch n y (encode I f n p)) ((nativeCopies I f S).fresh n) = _
  rw [PreparedCopies.dispatch_law,nativeCopies_readAt,tapeRead,decode_encode]
  rcases p with ⟨c,j⟩
  rfl

/-- Accepted outcomes are tested against the original challenge image after
the original native instrument reports its measured candidate. -/
theorem native_tape_success (n : ℕ) (y : Bits (d n)) (p : Copy I f n) :
    let P := (native S).copy n p.1 p.2 y
    success (f n) y (V19CHVJointOracle.labels ((nativeCopies I f S).dispatch n y
      (encode I f n p)) ((native S).initial n)) =
      ∑ a : P.Path, if accepts (f n) y (P.report a) then (Quantum.law P.instrument ((native S).initial n) a).toReal else 0 := by
  rw [native_tape_dispatch]
  exact success_paths _ _ _ _

/-- The mass of genuine tapes within the original fixed-width sampler. -/
def validMass (n : ℕ) : ℝ :=
  (Fintype.card (ValidTape I f n) : ℝ) / Fintype.card (Tape I f n)

theorem validMass_nonneg (n : ℕ) : 0 ≤ validMass I f n := by
  unfold validMass
  positivity

theorem validMass_le_one (n : ℕ) : validMass I f n ≤ 1 := by
  unfold validMass
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Tape I f n))).mpr
  rw [one_mul]
  exact_mod_cast Fintype.card_le_of_injective Subtype.val
    (Subtype.val_injective (p := fun t : Tape I f n => (decode I f n t).isSome))

/-- Average actual-image success with the tape uniform over its genuine
positions. The source of the challenge remains the original uniform input. -/
def validScore (n : ℕ) (run : Bits (d n) → Tape I f n → PMF (Option (Bits n))) : ℝ :=
  ∑ x : Bits n, ((PMF.uniformOfFintype (Bits n)) x).toReal *
    ∑ t : ValidTape I f n, ((PMF.uniformOfFintype (ValidTape I f n)) t).toReal *
      success (f n) (f n x) (run (f n x) t.val)

theorem validScore_over_copies (n : ℕ) (run : Bits (d n) → Tape I f n → PMF (Option (Bits n))) :
    validScore I f n run =
      ∑ x : Bits n, ((PMF.uniformOfFintype (Bits n)) x).toReal *
        ∑ p : Copy I f n, ((PMF.uniformOfFintype (Copy I f n)) p).toReal *
          success (f n) (f n x) (run (f n x) (encode I f n p)) := by
  unfold validScore
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [← (validEquiv I f n).sum_comp]
  simp only [validEquiv,Equiv.coe_fn_mk,PMF.uniformOfFintype_apply,Fintype.card_congr (validEquiv I f n)]

private theorem valid_sum (n : ℕ) (score : Tape I f n → ℝ) :
    validMass I f n * (∑ t : ValidTape I f n, ((PMF.uniformOfFintype (ValidTape I f n)) t).toReal * score t.val) =
      ∑ t : Tape I f n, if (decode I f n t).isSome then
        ((PMF.uniformOfFintype (Tape I f n)) t).toReal * score t else 0 := by
  have card : (Fintype.card (ValidTape I f n) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Fintype.card_pos (α := ValidTape I f n))
  have total : (Fintype.card (Tape I f n) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Fintype.card_pos (α := Tape I f n))
  have scale (t : ValidTape I f n) :
      validMass I f n * ((PMF.uniformOfFintype (ValidTape I f n)) t).toReal =
        ((PMF.uniformOfFintype (Tape I f n)) t.val).toReal := by
    simp only [validMass,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast]
    field_simp
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,scale,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun t : Tape I f n => (decode I f n t).isSome))
    (by intro t; simp) (fun t => (Fintype.card (Tape I f n) : ℝ)⁻¹ * score t),Finset.sum_filter]

theorem pooled_valid_score (read : ∀ n, V19HeavyPooledInversion.Local I f n) (n : ℕ) :
    (inversionProbability f (V19HeavyPooledInversion.pooled I f read) n).toReal =
      validMass I f n * validScore I f n (tapeRead I f read n) := by
  rw [OwfCommit.V19InverterTapeTheorem.inversion_eq,validScore,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← tape_average,OwfCommit.V19InverterTapeTheorem.success_bind,mul_left_comm,
    valid_sum I f n (fun t => success (f n) (f n x) (tapeRead I f read n (f n x) t))]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  cases h : decode I f n t with
  | none => simp [tapeRead,h,OwfCommit.V19InverterTapeTheorem.success_abort]
  | some _ => simp

theorem full_score_of_valid (run : InverterLaw d) (n : ℕ)
    (out : Bits (d n) → Tape I f n → PMF (Option (Bits n)))
    (execution : ∀ y, run n y = (PMF.uniformOfFintype (Tape I f n)).bind (out y)) :
    validMass I f n * validScore I f n out ≤ (inversionProbability f run n).toReal := by
  rw [OwfCommit.V19InverterTapeTheorem.inversion_eq,validScore,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [execution,OwfCommit.V19InverterTapeTheorem.success_bind,mul_left_comm,
    valid_sum I f n (fun t => success (f n) (f n x) (out (f n x) t))]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply Finset.sum_le_sum
  intro t _
  split
  · exact le_rfl
  · exact mul_nonneg ENNReal.toReal_nonneg (OwfCommit.V19InverterTapeTheorem.success_nonneg _ _ _)

/-- Actual native dispatch on the supplied image and fixed valid tape. -/
def nativeRun (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) : PMF (Option (Bits n)) :=
  V19CHVJointOracle.labels ((nativeCopies I f S).dispatch n y tape) ((native S).initial n)

theorem nativeRun_law (n : ℕ) : nativeRun I f S n = tapeRead I f (native S).readAt n := by
  funext y t
  change V19CHVJointOracle.labels ((nativeCopies I f S).dispatch n y t) ((nativeCopies I f S).fresh n) = _
  rw [PreparedCopies.dispatch_law,nativeCopies_readAt]

/-- Average the actual instrument outcome weights over independent
uniform original inputs and genuine copies. -/
theorem native_valid_born (n : ℕ) :
    validScore I f n (nativeRun I f S n) =
      ∑ x : Bits n, ((PMF.uniformOfFintype (Bits n)) x).toReal *
        ∑ p : Copy I f n, ((PMF.uniformOfFintype (Copy I f n)) p).toReal *
          (let P := (native S).copy n p.1 p.2 (f n x)
           ∑ a : P.Path, if accepts (f n) (f n x) (P.report a)
             then (Quantum.law P.instrument ((native S).initial n) a).toReal else 0) := by
  rw [validScore_over_copies]
  simp only [nativeRun,native_tape_success]

variable {M : ComputationModel d}
  {Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n)}

/-- A single comparison of the two measured averages over genuine tapes
and original OWF inputs suffices. Each invalid tape contributes zero to
the native score and at least zero to the registered machine. -/
def implementation (R : FairInput M Augmented) (widthBound : Polynomial (width I f))
    (code : ℕ → (Augmented (width I f)).UniformQPT)
    (average : ∀ t, ∀ᶠ n in atTop,
      validScore I f n (nativeRun I f S n) ≤
        validScore I f n (fun y tape => (Augmented (width I f)).run (code t) n (tapeInput n y tape)) +
          inversePower n t) :
    V19PrecisionInverter.Implementation M f S.pooled where
  machine t := R.sample (width I f) widthBound (code t)
  score t := by
    filter_upwards [average t] with n comparison
    let actual := fun (y : Bits (d n)) (tape : Tape I f n) =>
      (Augmented (width I f)).run (code t) n (tapeInput n y tape)
    let u := R.sample (width I f) widthBound (code t)
    have bound := full_score_of_valid I f (M.run u) n actual (fun y => R.run_sample _ _ _ _ y)
    have scaled := mul_le_mul_of_nonneg_left comparison (validMass_nonneg I f n)
    have loss := mul_le_mul_of_nonneg_right (validMass_le_one I f n)
      (V19PublicModelAsymptotic.inverse_pos n t).le
    rw [← V19PooledInverterInstrument.native_law S,Instruments.pooled_law,pooled_valid_score,← nativeRun_law]
    exact scaled.trans (by rw [mul_add]; exact add_le_add bound (by simpa only [one_mul] using loss))

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)

local notation "cal" => V19CHVIdealBound.calibration ideal

/-- The manuscript endpoints accept the measured average comparison
directly, with the same native challenge instrument and calibration. -/
theorem interpreterRun (R : FairInput M Augmented) (hashWidth : Polynomial F.input)
    (u : J.Program) (sign : Bool) (k a : ℕ)
    (code : ℕ → (Augmented (width I f)).UniformQPT)
    (average : ∀ t, ∀ᶠ n in atTop,
      validScore I f n (nativeRun I f (V19InverterTapeTheorem.family J reflectionFor ideal u sign k a) n) ≤
        validScore I f n (fun y tape => (Augmented (width I f)).run (code t) n (tapeInput n y tape)) +
          inversePower n t) :
    V19NativePreparedCommitment.InterpreterRun (I := I) (f := f) (M := M)
      J u sign k a (2 * (cal).constant) (reflectionFor u) := by
  let endpoints := V19PaperInterpreter.endpoints J u sign k a (cal).constant (reflectionFor u) (cal).cfg
    (OwfCommit.V19InverterTapeTheorem.paperBound J reflectionFor ideal u sign k a)
  refine ⟨endpoints,⟨?_⟩⟩
  exact implementation I f (V19InverterTapeTheorem.family J reflectionFor ideal u sign k a) R
    (width_polynomial I f hashWidth) code average

/-- A uniform explicit-tape code with one measured comparison at each
precision, averaged over the original inputs and the genuine tapes. -/
structure AverageCode (Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n))
    (u : J.Program) (sign : Bool) (k a : ℕ) where
  code : ℕ → (Augmented (width I f)).UniformQPT
  score : ∀ t, ∀ᶠ n in atTop,
    validScore I f n (nativeRun I f (V19InverterTapeTheorem.family J reflectionFor ideal u sign k a) n) ≤
      validScore I f n (fun y tape => (Augmented (width I f)).run (code t) n (tapeInput n y tape)) +
        inversePower n t

local notation "protocol" => V19PublicTheorem.protocol I.wire f

/-- The calibrated commitment uses the averaged native copy comparison
and the generic fair-tape closure of the original machine model. -/
theorem commitment (R : FairInput M Augmented) (hashWidth : Polynomial F.input)
    (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
    (estimates : V19FiniteGateCompiler.Estimates) (honest : efficient (V19PublicTheorem.protocol I.wire f))
    (target : V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M)
      J reflectionFor (2 * (cal).constant))
    (codes : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
      AverageCode I f J reflectionFor ideal Augmented u sign k a) :
    (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).uniformClassicalP protocol ∧
      PerfectlyCorrect protocol ∧
      StatisticallyHiding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol ∧
      CollapseBinding (V19NativePreparedCommitment.semantics (I := I) (f := f) J efficient).execution protocol :=
  V19NativePreparedCommitment.commitment hf estimates honest hashWidth (2 * (cal).constant)
    reflectionFor target (fun u sign k a =>
      interpreterRun I f J reflectionFor ideal R hashWidth u sign k a
        (codes u sign k a).code (codes u sign k a).score)

end
end OwfCommit.V19InverterValidExecution
