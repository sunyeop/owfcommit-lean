import OwfCommit.Binding.NativeSenderOpening
import OwfCommit.Opening.OpeningReadout
import OwfCommit.Binding.Reduction.SenderKey

/-! Collision probability for the matched first-branch sector of the actual
sender opening interaction, with all terminal histories at original weight. -/
namespace OwfCommit.SenderCollision

open TwoPhaseCommitment NativeSenderOpening OpeningReadout CompilerTarget
open scoped Classical ENNReal ComplexOrder
noncomputable section

variable (A : Schedule) (R : PublicStop.Rule) (C : Circuit) (n : ℕ)
  (i : Fin (A.copies.count n))

abbrev stopped := R.protocol A.copies.protocol
abbrev Terminal := Position C (stopped A R) n

/-- Only a normal-length, first-branch header with a decoded mask yields a
row. The transcript and opening state are those of the actual sender position. -/
def parse (p : Terminal A R C n) : Option (Row A R n i (localTest C (stopped A R) n p)) := do
  if normal : A.normal n = true then
    let wire := A.copies.readCopy n p.transcript i
    match header : (A.setup n).parseHeader (r₁ := A.firstRounds n) wire with
    | none => none
    | some head =>
      if first : head.second = false then
        match packet : (A.setup n).recordedBranch1Mask (r₁ := A.firstRounds n) wire with
        | none => none
        | some (seed,mask) => some ⟨p.transcript,fun _ => rfl,normal,head,header,first,seed,mask,packet⟩
      else none
  else none

theorem parse_transcript (p : Terminal A R C n) {row : Row A R n i (localTest C (stopped A R) n p)}
    (parsed : parse A R C n i p = some row) : row.transcript = p.transcript := by
  unfold parse at parsed
  split at parsed <;> try cases parsed
  dsimp only at parsed
  split at parsed <;> try cases parsed
  split at parsed <;> try cases parsed
  split at parsed <;> try cases parsed
  rfl

theorem parse_header_key (p : Terminal A R C n) (supported :
    some p ∈ (run C (stopped A R) n (R.valid n)).support)
    {row : Row A R n i (localTest C (stopped A R) n p)} (parsed : parse A R C n i p = some row) :
    row.head.key = (A.setup n).key (A.copies.receiverTape n p.tape i) := by
  have header := row.header
  rw [parse_transcript A R C n i p parsed] at header
  have reached := (reached_iff_support C (stopped A R) n (R.valid n) _ p).mpr supported
  exact SenderKey.header_key C A n i R row.normal reached header

private structure Measurement where
  gap : ℝ
  verified : ℝ
  trial : PMF Bool

private def skipped : Measurement := ⟨0,0,PMF.pure false⟩

section Native
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

private abbrev S := ProtocolGrid.schedule K f

variable (r : Fin ((S K f).copies.count n)) (positive : 1 ≤ n) (negate : Bool)
  (target : Bits (F.width n))

/-- On a supported row the collision experiment decodes the actual sampled
receiver key for this copy. -/
theorem parse_key (p : Terminal (S K f) R C n) (supported :
    some p ∈ (run C (stopped (S K f) R) n (R.valid n)).support)
    {row : Row (S K f) R n r (localTest C (stopped (S K f) R) n p)}
    (parsed : parse (S K f) R C n r p = some row) :
    row.decodedKey = K.read n ((Equiv.cast (congrArg Bits (ProtocolGrid.keyWidth K f n)))
      (((S K f).setup n).key ((S K f).copies.receiverTape n p.tape r))) :=
  congrArg (fun bits => K.read n ((Equiv.cast (congrArg Bits (ProtocolGrid.keyWidth K f n))) bits))
    (parse_header_key (S K f) R C n r p supported parsed)

private def selected {test : OpeningTest} (D : Row (S K f) R n r test) : Measurement :=
  let prob := fun measure => OpeningHybrid.probability
    (OpeningHybrid.share (R.restrictedTest n test) (S K f).copies.protocol n
      ((S K f).copies.honestOpening.shareLabels (R.restrictedTest n test) n)
      negate D.restrictedIndex measure)
  ⟨prob false - prob true,
    (test.challengeState (stopped (S K f) R) n false).trace.re,
    ((D.native positive negate).read target).map (accepts (F.targetHashGame.hash n D.decodedKey) target)⟩

private def measurement : Option (Terminal (S K f) R C n) → Measurement
  | none => skipped
  | some p => match parse (S K f) R C n r p with
    | none => skipped
    | some D =>
      if F.targetHashGame.hash n D.decodedKey target = D.head.hash then
        selected R n K f r positive negate target D
      else skipped

private def collisionProbability (M : Measurement) : ℝ := (M.trial true).toReal

private theorem selected_nonneg {test : OpeningTest} (D : Row (S K f) R n r test) :
    0 ≤ (selected R n K f r positive negate target D).verified :=
  (Complex.nonneg_iff.mp (OpeningHybrid.verified_pos test (stopped (S K f) R) n).trace_nonneg).1

private theorem selected_mass_le_one {test : OpeningTest} (D : Row (S K f) R n r test) :
    (selected R n K f r positive negate target D).verified ≤ 1 :=
  OpeningHybrid.verified_trace test (stopped (S K f) R) n

private theorem row_bounds (endState : Option (Terminal (S K f) R C n)) :
    let M := measurement R C n K f r positive negate target endState
    0 ≤ M.verified ∧ M.verified ≤ 1 ∧ 4*M.gap^2 ≤ M.verified * collisionProbability M := by
  rcases endState with _ | p
  · simp [measurement,skipped,collisionProbability]
  · cases parsed : parse (S K f) R C n r p with
    | none => simp [measurement,parsed,skipped,collisionProbability]
    | some D =>
      simp only [measurement,parsed]
      split <;> rename_i matched
      · exact ⟨selected_nonneg R n K f r positive negate target D,
          selected_mass_le_one R n K f r positive negate target D,
          D.squared_share_gap_le_native_collision positive negate target matched⟩
      · simp [skipped,collisionProbability]

private abbrev actualRun := run C (stopped (S K f) R) n (R.valid n)
private abbrev actualIndex := index C (stopped (S K f) R) n (R.valid n)
private abbrev mass := ProverResponseLaw.prefixWeight (actualRun R C n K f) (actualIndex R C n K f)

/-- The original weighted signed contribution of the selected share, restricted
to matching branch-one terminal rows. The target is a fixed pre-key input. -/
def selectedGap : ℝ := ∑ j, mass R C n K f j *
  (measurement R C n K f r positive negate target (actualIndex R C n K f j).val).gap

def selectedVerifiedMass : ℝ := ∑ j, mass R C n K f j *
  (measurement R C n K f r positive negate target (actualIndex R C n K f j).val).verified

/-- The native readout attempt returns `false` on aborted, nonmatching or
non-first-branch runs; their weights are retained by the binding experiment. -/
def collisionLaw : PMF Bool := (actualRun R C n K f).bind fun p =>
  (measurement R C n K f r positive negate target p).trial

private theorem collision_mass : ((collisionLaw R C n K f r positive negate target) true).toReal =
    ∑ j, mass R C n K f j * collisionProbability
      (measurement R C n K f r positive negate target (actualIndex R C n K f j).val) := by
  let μ := actualRun R C n K f
  let e := actualIndex R C n K f
  let attempt := fun p => (measurement R C n K f r positive negate target p).trial
  change ((μ.bind attempt) true).toReal = _
  rw [PMF.bind_apply]
  have subset : Function.support (fun p => μ p * attempt p true) ⊆ μ.support := by
    intro p hp
    exact (PMF.mem_support_iff μ p).mpr (mul_ne_zero_iff.mp hp).1
  rw [← tsum_subtype_eq_of_support_subset subset,
    ← e.tsum_eq (fun p => μ p.val * attempt p.val true), tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
    rfl
  · exact fun p _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((attempt _).apply_ne_top _)

theorem weighted_square {I : Type} [Fintype I] (w gap α p : I → ℝ)
    (weights : ∀ j, 0 ≤ w j) (verified : ∀ j, 0 ≤ α j) (collision : ∀ j, 0 ≤ p j)
    (rows : ∀ j, 4*gap j^2 ≤ α j*p j) :
    4*(∑ j, w j*gap j)^2 ≤ (∑ j, w j*α j)*(∑ j, w j*p j) := by
  let x j := Real.sqrt (w j*α j)
  let y j := Real.sqrt (w j*p j)
  have hx (j : I) : x j^2 = w j*α j := Real.sq_sqrt (mul_nonneg (weights j) (verified j))
  have hy (j : I) : y j^2 = w j*p j := Real.sq_sqrt (mul_nonneg (weights j) (collision j))
  have point (j : I) : 2*|w j*gap j| ≤ x j*y j := by
    have sq : (2*|w j*gap j|)^2 ≤ (x j*y j)^2 := by
      rw [mul_pow,sq_abs,mul_pow,mul_pow,hx,hy]
      calc
        _ = (w j)^2*(4*(gap j)^2) := by ring
        _ ≤ (w j)^2*(α j*p j) := mul_le_mul_of_nonneg_left (rows j) (sq_nonneg _)
        _ = _ := by ring
    exact (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp sq
  have signed : 2*|∑ j, w j*gap j| ≤ ∑ j, x j*y j := calc
    _ ≤ 2*(∑ j, |w j*gap j|) := by
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ j, 2*|w j*gap j| := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum fun j _ => point j
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset I) x y
  simp_rw [hx,hy] at cs
  have square := pow_le_pow_left₀ (by positivity : 0 ≤ 2*|∑ j, w j*gap j|) (signed.trans cs) 2
  rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (weights j) (verified j)),
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (weights j) (collision j))] at square
  norm_num at square
  exact square

/-- A measured success bound on the supported matched rows can replace the
canonical readout in the weighted bound. Unselected rows have zero gap and
zero verified mass. The run weights and signed gap remain the same. -/
theorem squared_selected_gap_le_success
    (success : (run C (stopped (S K f) R) n (R.valid n)).support → ℝ)
    (nonneg : ∀ o, 0 ≤ success o)
    (row : ∀ (p : Terminal (S K f) R C n) (supported : some p ∈ (actualRun R C n K f).support)
      (D : Row (S K f) R n r (localTest C (stopped (S K f) R) n p)),
      parse (S K f) R C n r p = some D →
      F.targetHashGame.hash n D.decodedKey target = D.head.hash →
      let test := localTest C (stopped (S K f) R) n p
      let prob := fun measure => OpeningHybrid.probability
        (OpeningHybrid.share (R.restrictedTest n test) (S K f).copies.protocol n
          ((S K f).copies.honestOpening.shareLabels (R.restrictedTest n test) n)
          negate D.restrictedIndex measure)
      4*(prob false - prob true)^2 ≤
        (test.challengeState (stopped (S K f) R) n false).trace.re * success ⟨some p,supported⟩) :
    4*(selectedGap R C n K f r positive negate target)^2 ≤
      selectedVerifiedMass R C n K f r positive negate target *
        (∑ j, mass R C n K f j * success (actualIndex R C n K f j)) := by
  let M := fun j => measurement R C n K f r positive negate target (actualIndex R C n K f j).val
  refine weighted_square (mass R C n K f) (fun j => (M j).gap) (fun j => (M j).verified)
    (fun j => success (actualIndex R C n K f j)) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => (row_bounds R C n K f r positive negate target _).1) (fun j => nonneg _) ?_
  intro j
  let result := actualIndex R C n K f j
  change 4*(measurement R C n K f r positive negate target result.val).gap^2 ≤
    (measurement R C n K f r positive negate target result.val).verified * success result
  rcases result with ⟨_ | p, supported⟩
  · simp [measurement,skipped]
  · cases parsed : parse (S K f) R C n r p with
    | none => simp [measurement,parsed,skipped]
    | some D =>
      by_cases matched : F.targetHashGame.hash n D.decodedKey target = D.head.hash
      · simpa only [measurement,parsed,matched,ite_true,selected] using row p supported D parsed matched
      · simp [measurement,parsed,matched,skipped]

/-- Aggregate the selected stopped share gap using the actual sender's
original run weights. This bounds only the matching first-branch sector. -/
theorem squared_selected_gap_le_collision :
    4*(selectedGap R C n K f r positive negate target)^2 ≤
      selectedVerifiedMass R C n K f r positive negate target *
        ((collisionLaw R C n K f r positive negate target) true).toReal := by
  rw [collision_mass]
  let M := fun j => measurement R C n K f r positive negate target (actualIndex R C n K f j).val
  exact weighted_square (mass R C n K f) (fun j => (M j).gap) (fun j => (M j).verified)
    (fun j => collisionProbability (M j)) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => (row_bounds R C n K f r positive negate target _).1) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => (row_bounds R C n K f r positive negate target _).2.2)

theorem selectedVerifiedMass_le_one : selectedVerifiedMass R C n K f r positive negate target ≤ 1 := by
  unfold selectedVerifiedMass
  refine (Finset.sum_le_sum (g := mass R C n K f) fun j _ => ?_).trans
    (ProverResponseLaw.prefixWeight_sum (actualRun R C n K f) (actualIndex R C n K f)).le
  calc
    _ ≤ mass R C n K f j * 1 := mul_le_mul_of_nonneg_left
      (row_bounds R C n K f r positive negate target (actualIndex R C n K f j).val).2.1
      (ENNReal.toReal_nonneg : 0 ≤ mass R C n K f j)
    _ = _ := mul_one _

end Native
end
end OwfCommit.SenderCollision
