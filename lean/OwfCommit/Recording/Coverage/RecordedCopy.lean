import OwfCommit.Recording.Coverage.RecordedCollision
import OwfCommit.Recording.Coverage.RecordedSecond
import OwfCommit.Recording.Estimates.PreKeyInstrument

/-! A single stopped recorder and reversible implementation serve both
eligible branches of one scheduled copy. Their verification sectors are
disjoint because both header decoders read the same branch reply. -/
namespace OwfCommit.RecordedCopy

open PublicHashKey NativeSenderOpening RecordedRun InstrumentReflection
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
variable (i : Fin ((A I f).copies.count n)) {W : ℕ} [NeZero W] (rec : Recorder F C n W)
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n) (dummy : Bits (F.width n))

private theorem exclusive {p : Position C (P I f R) n}
    {D : OpeningReadout.Row (A I f) R n i (localTest C (P I f R) n p)}
    {B : SecondReadout.Row (A I f) R n i (localTest C (P I f R) n p)}
    (one : SenderCollision.parse (A I f) R C n i p = some D)
    (two : SecondReadout.parse (A I f) R C n i p = some B) : False := by
  have hd := D.header
  have hb := B.header
  rw [SenderCollision.parse_transcript (A I f) R C n i p one] at hd
  rw [← SenderUnlisted.parse_transcript C I.wire f R n i two] at hb
  have same := congrArg (fun h => h.second) (Option.some.inj (hd.symm.trans hb))
  exact Bool.false_ne_true (D.first.symm.trans (same.trans B.second))

omit [NeZero W] in
theorem mass_at (u : RecordedSecond.Draw I f C R n W) :
    (RecordedCollision.sector I f C R n i negate u).2 +
      (RecordedSecond.measurement I f C R n i L negate positive u).verified ≤ 1 := by
  rcases u with ⟨s,tape,_ | p⟩
  · change (0:ℝ)+0 ≤ 1
    norm_num
  · let test := localTest C (P I f R) n p
    have bound := CompilerTarget.OpeningHybrid.verified_trace test (P I f R) n
    cases h₁ : SenderCollision.parse (A I f) R C n i p with
    | none =>
      cases h₂ : SecondReadout.parse (A I f) R C n i p with
      | none => simp [RecordedCollision.sector,RecordedSecond.measurement,SenderUnlisted.measure,
          A,h₁,h₂,SenderUnlisted.skipped]
      | some B =>
        simp only [RecordedCollision.sector,RecordedSecond.measurement,SenderUnlisted.measure,h₁,h₂,zero_add]
        split <;> first | exact bound | norm_num [SenderUnlisted.skipped]
    | some D =>
      cases h₂ : SecondReadout.parse (A I f) R C n i p with
      | some B => exact (exclusive I f C R n i h₁ h₂).elim
      | none =>
        simp only [RecordedCollision.sector,RecordedSecond.measurement,SenderUnlisted.measure,
          h₁,h₂,SenderUnlisted.skipped,add_zero]
        split <;> first | exact bound | norm_num

omit [NeZero W] in
theorem verified_mass :
    RecordedCollision.selectedVerifiedMass I f C R n i rec negate +
      RecordedSecond.average I f C R n i rec L negate positive SenderUnlisted.Measurement.verified ≤ 1 := by
  let μ := joint I f C R n i rec
  let e := RecordedCollision.jointIndex I f C R n i rec
  change (∑ j, ProverResponseLaw.prefixWeight μ e j * _) + (∑ j, ProverResponseLaw.prefixWeight μ e j * _) ≤ 1
  rw [← Finset.sum_add_distrib,← ProverResponseLaw.prefixWeight_sum μ e]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (mass_at I f C R n i L negate positive (e j).val) (show 0 ≤ ProverResponseLaw.prefixWeight μ e j from ENNReal.toReal_nonneg)

/-- Bound the sum of the two retained signed contributions with one list
factor on the collision experiment and one fair-coin factor on the forced
fresh-word experiment. Each success probability includes aborts. -/
theorem retained_gap (normal : (A I f).normal n = true) :
    4*(RecordedCollision.selectedGap I f C R n i rec negate +
      RecordedSecond.average I f C R n i rec L negate positive SenderUnlisted.Measurement.gap)^2 ≤
      (W : ℝ) * (RecordedCollision.experiment I f C R n i rec L negate dummy positive true).toReal +
        ((((RecordedSecond.words I f C R n i L negate positive (RecordedSecond.forced I f C R n i rec true)).map
          Option.isSome) true).toReal / 2) := by
  let gap₁ := RecordedCollision.selectedGap I f C R n i rec negate
  let gap₂ := RecordedSecond.average I f C R n i rec L negate positive SenderUnlisted.Measurement.gap
  let m₁ := RecordedCollision.selectedVerifiedMass I f C R n i rec negate
  let m₂ := RecordedSecond.average I f C R n i rec L negate positive SenderUnlisted.Measurement.verified
  let p₁ := (W : ℝ) * (RecordedCollision.experiment I f C R n i rec L negate dummy positive true).toReal
  let p₂ := (((RecordedSecond.words I f C R n i L negate positive
    (RecordedSecond.forced I f C R n i rec true)).map Option.isSome) true).toReal / 2
  have one : 4*gap₁^2 ≤ m₁*p₁ := by simpa only [mul_assoc] using
      RecordedCollision.sender_collision I f C R n i rec L negate dummy positive normal
  have two : 4*gap₂^2 ≤ m₂*p₂ := RecordedSecond.recorded_gap I f C R n i rec L negate positive
  have m₁pos : 0 ≤ m₁ := Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg
    (RecordedCollision.sector_nonneg I f C R n i negate _)
  have m₂pos : 0 ≤ m₂ := Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg
    (SenderUnlisted.row_bounds C L I.wire f R n i negate positive _ _).1
  have p₁pos : 0 ≤ p₁ := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have p₂pos : 0 ≤ p₂ := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have both := SenderCollision.weighted_square (fun _ : Bool => 1)
    (fun b => if b then gap₁ else gap₂) (fun b => if b then m₁ else m₂) (fun b => if b then p₁ else p₂)
    (fun _ => zero_le_one) (fun b => by cases b <;> assumption)
    (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
  simp only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,one_mul] at both
  exact both.trans ((mul_le_mul_of_nonneg_right (verified_mass I f C R n i rec L negate positive) (add_nonneg p₁pos p₂pos)).trans_eq (one_mul _))

section Selection

variable (pick : PMF (Fin ((A I f).copies.count n)))
  (recordAt : Fin ((A I f).copies.count n) → Recorder F C n W)

private abbrev MemoryAt (j : Fin ((A I f).copies.count n)) :=
  SenderStages.Saved I f n j (M := (Slots F n W × SenderStages.View C) × Fin W)

/-- Select the copy and a saved target before the challenger supplies its
key. Keep the selected copy along with that stage's private state. -/
def first : PMF (Bits (F.width n) × ((j : Fin ((A I f).copies.count n)) × MemoryAt I f C n (W := W) j)) :=
  pick.bind fun j => (RecordedCollision.first I f C R n j (recordAt j) dummy).map fun s => (s.1,⟨j,s.2⟩)

def collision : PMF Bool :=
  (first I f C R n dummy pick recordAt).bind fun s => (Index.keys F n).bind fun k =>
    (RecordedCollision.second I f C R n s.2.1 L negate positive k s.1 s.2.2).map
      (CompilerTarget.accepts (F.targetHashGame.hash n k) s.1)

theorem collision_eq : collision I f C R n L negate positive dummy pick recordAt =
    pick.bind (fun j => RecordedCollision.experiment I f C R n j (recordAt j) L negate dummy positive) := by
  simp only [collision,first,PMF.bind_bind,PMF.bind_map,Function.comp_def,
    RecordedCollision.experiment]

def fresh : PMF (Option (Bits (F.width n))) :=
  pick.bind fun j => RecordedSecond.words I f C R n j L negate positive
    (RecordedSecond.forced I f C R n j (recordAt j) true)

def gap : ℝ := ∑ j, (pick j).toReal * (RecordedCollision.selectedGap I f C R n j (recordAt j) negate +
  RecordedSecond.average I f C R n j (recordAt j) L negate positive SenderUnlisted.Measurement.gap)

private theorem bind_prob {X : Type} [Fintype X] (p : PMF X) (q : X → PMF Bool) :
    ((p.bind q) true).toReal = ∑ x, (p x).toReal * (q x true).toReal := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · exact fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((q x).apply_ne_top true)

/-- One challenge is enough for any independently sampled copy, including
the uniform choice of threshold and repetition. -/
theorem sampled_gap (normal : (A I f).normal n = true) :
    4*(gap I f C R n L negate positive pick recordAt)^2 ≤
      (W : ℝ) * (collision I f C R n L negate positive dummy pick recordAt true).toReal +
        (((fresh I f C R n L negate positive pick recordAt).map Option.isSome) true).toReal / 2 := by
  let g j := RecordedCollision.selectedGap I f C R n j (recordAt j) negate +
    RecordedSecond.average I f C R n j (recordAt j) L negate positive SenderUnlisted.Measurement.gap
  let pc j := RecordedCollision.experiment I f C R n j (recordAt j) L negate dummy positive
  let pf j := (RecordedSecond.words I f C R n j L negate positive
    (RecordedSecond.forced I f C R n j (recordAt j) true)).map Option.isSome
  let prob j := (W : ℝ) * (pc j true).toReal + (pf j true).toReal / 2
  have sum := SenderCollision.weighted_square (fun j => (pick j).toReal) g (fun _ => 1) prob
    (fun _ => ENNReal.toReal_nonneg) (fun _ => zero_le_one)
    (fun _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) (by positivity))
    (fun j => by simpa only [one_mul] using retained_gap I f C R n j (recordAt j) L negate positive dummy normal)
  have one := SourceRepairCost.expectation_const pick 1
  change (∑ j, (pick j).toReal * 1) = 1 at one
  rw [one,one_mul] at sum
  change 4 * (gap I f C R n L negate positive pick recordAt)^2 ≤ ∑ j, (pick j).toReal * prob j at sum
  rw [collision_eq,bind_prob,fresh,PMF.map_bind,bind_prob,Finset.mul_sum,Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine sum.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  change (pick j).toReal * ((W : ℝ)*(pc j true).toReal + (pf j true).toReal / 2) = _
  ring

end Selection
end
end OwfCommit.RecordedCopy
