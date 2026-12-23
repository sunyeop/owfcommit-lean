import V19RecordedRun
import V19InstrumentReflection

/-! Select the first-branch sector by a hit anywhere in the saved pre-key list.
The physical collision attempt uses just the independently sampled slot. -/
namespace OwfCommit.V19RecordedCollision

open V19PublicKey V19KeyInjection V19RecordedRun NativeSenderOpening V19OpeningReadout CompilerTarget
open scoped Classical ENNReal ComplexOrder
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (I : Index F) (f : FunctionFamily d) (C : Circuit) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := V19Grid.schedule I.wire f
private abbrev P := R.protocol (S I f).copies.protocol
private abbrev Terminal := V19SenderCollision.Terminal (S I f) R C n
variable (i : Fin ((S I f).copies.count n))

/-- Decode the native challenge directly from the selected copy's tape. -/
def tapeKey (r : Tape (S I f) n) : Index.Keys F n :=
  I.wire.read n ((Equiv.cast (congrArg Bits (V19Grid.keyWidth I.wire f n)))
    (layout (S I f) n i r).1)

@[simp] theorem tapeKey_inject (key : Index.Keys F n) (z : Rest (S I f) n i) :
    tapeKey I f n i (inject (S I f) n i (V19KeyInjection.send I f n key) z) = key := by
  unfold tapeKey
  rw [layout_read,(read_inject (S I f) n i (V19KeyInjection.send I f n key) z).1]
  simp only [V19KeyInjection.send,Equiv.apply_symm_apply,I.read_send]

variable {W : ℕ} [NeZero W] (rec : Recorder F C n W)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool)

private abbrev RecordedTerminal := Slots F n W × Tape (S I f) n × Option (Terminal I f C R n)

/-- Empty slots, aborted runs and unmatched first-branch digests yield no candidate. -/
def candidate (positive : 1 ≤ n) (a : Bits (F.width n)) (entry : Option (Bits (F.width n)))
    (r : Tape (S I f) n) : Option (Terminal I f C R n) → PMF (Option (Bits (F.width n)))
  | none => PMF.pure none
  | some p => match V19SenderCollision.parse (S I f) R C n i p with
    | none => PMF.pure none
    | some D =>
      if entry = some a ∧ F.targetHashGame.hash n (tapeKey I f n i r) a = D.head.hash then
        let dilation := V19InstrumentReflection.ofUnitary C (P I f R) n p negate
          (L.implement p.transcript p.control) (L.initialized p.transcript p.control)
        V19PhysicalReadout.response D dilation.gates positive a
      else PMF.pure none

variable (dummy : Bits (F.width n)) (positive : 1 ≤ n)

def first : PMF (Bits (F.width n) × V19SenderStages.Saved I f n i
    (M := (Slots F n W × V19SenderStages.View C) × Fin W)) :=
  V19SenderStages.first I f C R n i (V19SenderStages.selectSlot C n (record rec) dummy)

def second (key : Index.Keys F n) (a : Bits (F.width n))
    (saved : V19SenderStages.Saved I f n i (M := (Slots F n W × V19SenderStages.View C) × Fin W)) :
    PMF (Option (Bits (F.width n))) :=
  V19SenderStages.second I f n i (fun tape target data =>
    (suffix I f C R n i tape data.1.2).bind
      (candidate I f C R n i L negate positive target (data.1.1 data.2) tape)) key a saved

/-- The native game chooses the target and its slot before sampling the key,
then checks the returned measured candidate using that key. -/
def experiment : PMF Bool :=
  (first I f C R n i rec dummy).bind fun (a,saved) =>
    (Index.keys F n).bind fun key =>
      (second I f C R n i L negate positive key a saved).map
        (accepts (F.targetHashGame.hash n key) a)

private def score (a : Bits (F.width n)) (entry : Option (Bits (F.width n)))
    (y : Tape (S I f) n × Option (Terminal I f C R n)) : PMF Bool :=
  (candidate I f C R n i L negate positive a entry y.1 y.2).map
    (accepts (F.targetHashGame.hash n (tapeKey I f n i y.1)) a)

def slotTrial (row : RecordedTerminal I f C R n (W := W)) (l : Fin W) : PMF Bool :=
  score I f C R n i L negate positive ((row.1 l).getD dummy) (row.1 l) row.2

def actualExperiment : PMF Bool :=
  (joint I f C R n i rec).bind fun row =>
    (PMF.uniformOfFintype (Fin W)).bind (slotTrial I f C R n i L negate dummy positive row)

theorem experiment_eq_actual (normal : (S I f).normal n = true) :
    experiment I f C R n i rec L negate dummy positive =
      actualExperiment I f C R n i rec L negate dummy positive := by
  have law := V19SenderStages.recorded_game I f C R n i (record rec) dummy normal
    (fun tape view => (suffix I f C R n i tape view).map (tape,·))
    (score I f C R n i L negate positive)
  dsimp only at law
  simp only [PMF.bind_map, Function.comp_def] at law
  refine (Eq.trans ?_ law).trans ?_
  · unfold experiment first second V19SenderStages.second
    congr 1
    funext am
    rcases am with ⟨a,z,list,slot⟩
    dsimp only
    congr 1
    funext key
    let tape := inject (S I f) n i (V19KeyInjection.send I f n key) z
    change ((suffix I f C R n i tape list.2).bind
      (candidate I f C R n i L negate positive a (list.1 slot) tape)).map
        (accepts (F.shiftedHash n key) a) = _
    rw [PMF.map_bind]
    congr 1
    funext terminal
    simp only [score,tapeKey_inject]
    rfl
  · unfold actualExperiment joint
    simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
    rfl

private def rowGap {test : OpeningTest} (D : Row (S I f) R n i test) (negate : Bool) : ℝ :=
  let prob := fun measure => OpeningHybrid.probability
    (OpeningHybrid.share (R.restrictedTest n test) (S I f).copies.protocol n
      ((S I f).copies.honestOpening.shareLabels (R.restrictedTest n test) n)
      negate D.restrictedIndex measure)
  prob false - prob true

def rowVerified (test : OpeningTest) : ℝ :=
  (test.challengeState (P I f R) n false).trace.re

/-- A native digest hit in at least one saved slot selects the row once. -/
def hit (list : Slots F n W) (tape : Tape (S I f) n) (digest : Message) : Prop :=
  ∃ l a, list l = some a ∧ F.targetHashGame.hash n (tapeKey I f n i tape) a = digest

def sector (row : RecordedTerminal I f C R n (W := W)) : ℝ × ℝ :=
  match row.2.2 with
  | none => (0,0)
  | some p => match V19SenderCollision.parse (S I f) R C n i p with
    | none => (0,0)
    | some D =>
      if hit I f n i row.1 row.2.1 D.head.hash then
        (rowGap I f R n i D negate, rowVerified I f R n (localTest C (P I f R) n p))
      else (0,0)

private abbrev μ := joint I f C R n i rec

abbrev jointIndex := V19RecordedRun.jointIndex I f C R n i rec

abbrev weight := ProverResponseLaw.prefixWeight (μ I f C R n i rec) (jointIndex I f C R n i rec)

/-- The signed gap of the union of matched branch-one rows. -/
def selectedGap : ℝ :=
  ∑ j, weight I f C R n i rec j * (sector I f C R n i negate (jointIndex I f C R n i rec j).val).1

def selectedVerifiedMass : ℝ :=
  ∑ j, weight I f C R n i rec j * (sector I f C R n i negate (jointIndex I f C R n i rec j).val).2

private def slotMass (row : RecordedTerminal I f C R n (W := W)) : ℝ :=
  ∑ l, (slotTrial I f C R n i L negate dummy positive row l true).toReal

omit [NeZero W] in
theorem sector_nonneg (row : RecordedTerminal I f C R n (W := W)) :
    0 ≤ (sector I f C R n i negate row).2 := by
  rcases row with ⟨list,tape,_ | p⟩
  · exact le_rfl
  · cases parsed : V19SenderCollision.parse (S I f) R C n i p with
    | none => simp [sector,parsed]
    | some D =>
      simp only [sector,parsed]
      split
      · exact (Complex.nonneg_iff.mp (OpeningHybrid.verified_pos _ (P I f R) n).trace_nonneg).1
      · exact le_rfl

omit [NeZero W] in
private theorem sector_bound (row : (μ I f C R n i rec).support) :
    4 * (sector I f C R n i negate row.val).1 ^ 2 ≤
      (sector I f C R n i negate row.val).2 * slotMass I f C R n i L negate dummy positive row.val := by
  rcases row with ⟨⟨list,tape,_ | p⟩, supported⟩
  · simp [sector]
  cases parsed : V19SenderCollision.parse (S I f) R C n i p with
  | none => simp [sector,parsed]
  | some D =>
    by_cases matched : hit I f n i list tape D.head.hash
    · have hasHit := matched
      obtain ⟨l,a,entry,hits⟩ := hasHit
      obtain ⟨same,replies⟩ := joint_answered I f C R n i rec supported
      have publicHeader := D.header
      rw [V19SenderCollision.parse_transcript (S I f) R C n i p parsed] at publicHeader
      have hk := V19SenderKey.header_key_of_replies C (S I f) n i R D.normal
        (same.symm ▸ replies) publicHeader
      have keyEq : D.decodedKey = tapeKey I f n i tape := by
        unfold tapeKey
        rw [layout_read]
        change I.wire.read n ((Equiv.cast (congrArg Bits (V19Grid.keyWidth I.wire f n))) D.head.key) = _
        rw [hk,same]
      have matching : F.targetHashGame.hash n D.decodedKey a = D.head.hash := keyEq ▸ hits
      let dilation := V19InstrumentReflection.ofUnitary C (P I f R) n p negate
        (L.implement p.transcript p.control) (L.initialized p.transcript p.control)
      have point : 4 * (rowGap I f R n i D negate) ^ 2 ≤
          rowVerified I f R n (localTest C (P I f R) n p) *
            V19PhysicalReadout.measuredCollision D dilation.gates positive a :=
        V19PhysicalReadout.squared_gap_le_measured_collision D dilation.gates negate positive a
          dilation.compression matching
      have attempt : V19PhysicalReadout.measuredCollision D dilation.gates positive a =
          (slotTrial I f C R n i L negate dummy positive (list,tape,some p) l true).toReal := by
        simp [slotTrial,score,candidate,parsed,entry,hits,V19PhysicalReadout.measuredCollision,dilation,keyEq]
      simp only [sector,parsed,matched,ite_true]
      change _ ≤ rowVerified I f R n _ * _
      refine point.trans ?_
      apply mul_le_mul_of_nonneg_left _
        (by simpa only [sector,parsed,matched,ite_true] using sector_nonneg I f C R n i negate (list,tape,some p))
      rw [attempt]
      unfold slotMass
      exact Finset.single_le_sum
        (f := fun j => (slotTrial I f C R n i L negate dummy positive (list,tape,some p) j true).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ l)
    · simp [sector,parsed,matched]

private theorem weighted_true {X : Type} {k : ℕ} (p : PMF X) (e : Fin k ≃ p.support)
    (trial : X → PMF Bool) : ((p.bind trial) true).toReal =
      ∑ j, ProverResponseLaw.prefixWeight p e j * (trial (e j).val true).toReal := by
  rw [ProverResponseLaw.Sectors.bind_support p e,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,ProverResponseLaw.prefixWeight]
  · exact fun j _ => ENNReal.mul_ne_top (p.apply_ne_top _) ((trial _).apply_ne_top _)

private theorem uniform_true (trial : Fin W → PMF Bool) :
    (((PMF.uniformOfFintype (Fin W)).bind trial) true).toReal =
      (∑ l, (trial l true).toReal) / (W : ℝ) := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,← Finset.mul_sum,div_eq_inv_mul]
  · exact fun l _ => ENNReal.mul_ne_top ((PMF.uniformOfFintype (Fin W)).apply_ne_top _) ((trial l).apply_ne_top _)

private theorem actual_mass :
    (W : ℝ) * (actualExperiment I f C R n i rec L negate dummy positive true).toReal =
      ∑ j, weight I f C R n i rec j * slotMass I f C R n i L negate dummy positive
        (jointIndex I f C R n i rec j).val := by
  unfold actualExperiment
  rw [weighted_true _ (jointIndex I f C R n i rec)]
  simp only [uniform_true,slotMass,← mul_div_assoc,← Finset.sum_div]
  rw [mul_div_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne W))]

/-- The union of digest-hit rows needs one list-length factor in collision
probability. Each row is weighted by the unconditioned recorded sender run. -/
theorem sender_collision (normal : (S I f).normal n = true) :
    4 * (selectedGap I f C R n i rec negate) ^ 2 ≤
      selectedVerifiedMass I f C R n i rec negate * (W : ℝ) *
        (experiment I f C R n i rec L negate dummy positive true).toReal := by
  rw [experiment_eq_actual I f C R n i rec L negate dummy positive normal,mul_assoc,actual_mass]
  exact V19SenderCollision.weighted_square (weight I f C R n i rec)
    (fun j => (sector I f C R n i negate (jointIndex I f C R n i rec j).val).1)
    (fun j => (sector I f C R n i negate (jointIndex I f C R n i rec j).val).2)
    (fun j => slotMass I f C R n i L negate dummy positive (jointIndex I f C R n i rec j).val)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => sector_nonneg I f C R n i negate _)
    (fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (fun _ => sector_bound I f C R n i rec L negate dummy positive _)

end
end OwfCommit.V19RecordedCollision
