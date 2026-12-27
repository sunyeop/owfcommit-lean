import OwfCommit.Recording.Coverage.RecordedRun
import OwfCommit.Binding.Reduction.SenderUnlisted

/-! The second branch after a measurement at the pre-key cut. Both
experiments resume the actual sender from the recorder's returned private
state. The same saved list is used in the digest and freshness tests. -/
namespace OwfCommit.RecordedSecond

open RecordedRun BranchExecution NativeSenderOpening KeyInjection PublicHashKey
open SenderUnlisted SecondReadout UnlistedOpening InstrumentReflection
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
variable (i : Fin ((A I f).copies.count n)) {W : ℕ} (rec : Recorder F C n W)

abbrev Draw (W : ℕ) := Slots F n W × Tape (A I f) n × Option (Position C (P I f R) n)

def fixedTape (tape : Tape (A I f) n) : PMF (Draw I f C R n W) :=
  (cutView I f C R n i tape).bind fun view =>
    (record rec view).bind fun s =>
      (suffix I f C R n i tape s.2).map fun o => (s.1,tape,o)

def forced (b : Bool) : PMF (Draw I f C R n W) :=
  (PMF.uniformOfFintype (Coins (A I f) n i)).bind fun z =>
    fixedTape I f C R n i rec (force (A I f) n i b z)

/-- Change only the selected copy's branch coin. Even after a disturbing
measurement, each conditional experiment has its original weight. -/
theorem joint_mixture : joint I f C R n i rec =
    (PMF.uniformOfFintype Bool).bind (forced I f C R n i rec) := by
  change (PMF.uniformOfFintype (Tape (A I f) n)).bind (fixedTape I f C R n i rec) = _
  rw [← PermutationDecoder.map_uniform (coinLayout (A I f) n i).symm,PMF.bind_map,
    NativeTape.Reader.uniform_pair,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def,force_is_layout]
  rfl

/-- One common distribution of recorded lists and retained states feeds
both suffixes. The selected branch coin can be sampled after recording. -/
theorem record_before_coin (normal : (A I f).normal n = true) :
    joint I f C R n i rec = (PMF.uniformOfFintype (Coins (A I f) n i)).bind fun z =>
      (cutView I f C R n i (force (A I f) n i false z)).bind fun view =>
        (record rec view).bind fun s =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            let tape := force (A I f) n i b z
            (suffix I f C R n i tape s.2).map fun o => (s.1,tape,o) := by
  have common (z : Coins (A I f) n i) (b : Bool) :
      cutView I f C R n i (force (A I f) n i b z) = cutView I f C R n i (force (A I f) n i false z) :=
    prefix_before (A I f) n i R C normal z b false _ (Nat.le_succ _)
  rw [joint_mixture]
  change ((PMF.uniformOfFintype Bool).bind fun b => forced I f C R n i rec b) = _
  simp only [forced,fixedTape,common]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (PMF.uniformOfFintype (Coins (A I f) n i))]
  congr 1
  funext z
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (cutView I f C R n i (force (A I f) n i false z))]
  congr 1
  funext view
  exact PMF.bind_comm _ _ _

private theorem forced_in_joint (b : Bool) {u : Draw I f C R n W}
    (live : u ∈ (forced I f C R n i rec b).support) : u ∈ (joint I f C R n i rec).support := by
  rw [joint_mixture]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨b,by simp,live⟩

private theorem forced_tape (b : Bool) {u : Draw I f C R n W}
    (live : u ∈ (forced I f C R n i rec b).support) :
    ((A I f).setup n).branch ((A I f).copies.receiverTape n u.2.1 i) = b := by
  obtain ⟨z,_,a⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨view,_,s⟩ := (PMF.mem_support_bind_iff _ _ _).mp a
  obtain ⟨saved,_,t⟩ := (PMF.mem_support_bind_iff _ _ _).mp s
  obtain ⟨o,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp t
  exact (force_read (A I f) n i b z).2.1

def savedWords (s : Slots F n W) : List (Bits (F.width n)) := (List.ofFn s).filterMap id

variable (L : Implementation C) (negate : Bool) (positive : 1 ≤ n)

def measurement (u : Draw I f C R n W) : Measurement (F.width n) :=
  measure C L I.wire f R n i negate positive (fun _ => savedWords n u.1) u.2.2

def words (μ : PMF (Draw I f C R n W)) : PMF (Option (Bits (F.width n))) :=
  μ.bind fun u => (measurement I f C R n i L negate positive u).words

private theorem no_first (u : Draw I f C R n W)
    (live : u ∈ (forced I f C R n i rec false).support) (x : Bits (F.width n)) :
    (measurement I f C R n i L negate positive u).words (some x) = 0 := by
  rcases u with ⟨s,tape,_ | p⟩
  · change PMF.pure (none : Option (Bits (F.width n))) (some x) = 0
    simp
  · by_contra hit
    have observed := (PMF.mem_support_iff _ _).mpr hit
    obtain ⟨D,parsed,_,_,_⟩ := measured_fresh C L I.wire f R n i negate positive
      (fun _ => savedWords n s) observed
    have joint := forced_in_joint I f C R n i rec false live
    obtain ⟨sameTape,answered⟩ := joint_answered I f C R n i rec joint
    rw [← sameTape] at answered
    have header := D.header
    rw [← parse_transcript C I.wire f R n i parsed] at header
    have hb := header_branch_of_replies (A I f) n i R C D.normal answered header
    rw [sameTape, forced_tape I f C R n i rec false live] at hb
    exact Bool.false_ne_true (hb.symm.trans D.second)

theorem word_atom (x : Bits (F.width n)) :
    words I f C R n i L negate positive (joint I f C R n i rec) (some x) =
      (1/2 : ℝ≥0∞) * words I f C R n i L negate positive (forced I f C R n i rec true) (some x) := by
  have never : words I f C R n i L negate positive (forced I f C R n i rec false) (some x) = 0 := by
    rw [words,PMF.bind_apply]
    exact ENNReal.tsum_eq_zero.mpr fun u => by
      by_cases h : u ∈ (forced I f C R n i rec false).support
      · rw [no_first I f C R n i rec L negate positive u h x,mul_zero]
      · have hz := not_ne_iff.mp (mt (PMF.mem_support_iff _ _).mpr h)
        rw [hz,zero_mul]
  rw [words,joint_mixture,PMF.bind_bind,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  change _ * words _ _ _ _ _ _ _ _ _ _ _ + _ * words _ _ _ _ _ _ _ _ _ _ _ = _
  rw [never]
  simp [PMF.uniformOfFintype_apply,one_div]

/-- Any successful forced output was checked against the list actually
written on that run, including a recorder that changes the sender's state. -/
theorem forced_fresh (x : Bits (F.width n))
    (hit : some x ∈ (words I f C R n i L negate positive (forced I f C R n i rec true)).support) :
    ∃ (s : Slots F n W) (tape : Tape (A I f) n) (p : Position C (P I f R) n)
      (D : Row (A I f) R n i (localTest C (P I f R) n p)),
      (s,tape,some p) ∈ (forced I f C R n i rec true).support ∧ x ∉ savedWords n s ∧
      publicWord D positive = some x ∧ F.targetHashGame.hash n (key D) x = D.head.hash ∧
      D.head.key = ((A I f).setup n).key ((A I f).copies.receiverTape n tape i) := by
  obtain ⟨⟨s,tape,_ | p⟩,live,read⟩ := (PMF.mem_support_bind_iff _ _ _).mp hit
  · change some x ∈ (PMF.pure (none : Option (Bits (F.width n)))).support at read
    simp at read
  · obtain ⟨D,parsed,σ,absent,hash⟩ := measured_fresh C L I.wire f R n i negate positive
      (fun _ => savedWords n s) read
    obtain ⟨sameTape,answered⟩ := joint_answered I f C R n i rec (forced_in_joint I f C R n i rec true live)
    rw [← sameTape] at answered
    have header := D.header
    rw [← parse_transcript C I.wire f R n i parsed] at header
    have keyEq := SenderKey.header_key_of_replies C _ n i R D.normal answered header
    exact ⟨s,tape,p,D,live,absent,σ,hash,sameTape ▸ keyEq⟩

private abbrev ix := RecordedRun.jointIndex I f C R n i rec

def average (score : Measurement (F.width n) → ℝ) : ℝ :=
  let μ := joint I f C R n i rec
  let e := ix I f C R n i rec
  ∑ j, ProverResponseLaw.prefixWeight μ e j * score (measurement I f C R n i L negate positive (e j).val)

/-- The original signed gap and verified mass of the recorded sender
experiment are bounded by its actual forced fresh-word probability. -/
theorem recorded_gap :
    4*(average I f C R n i rec L negate positive Measurement.gap)^2 ≤
      average I f C R n i rec L negate positive Measurement.verified *
        ((((words I f C R n i L negate positive (forced I f C R n i rec true)).map Option.isSome) true).toReal / 2) := by
  let μ := joint I f C R n i rec
  let m := measurement I f C R n i L negate positive (W := W)
  have h := Measurement.weighted μ (ix I f C R n i rec) m (fun u _ =>
    row_bounds C L I.wire f R n i negate positive (fun _ => savedWords n u.1) u.2.2)
  change 4*(average I f C R n i rec L negate positive Measurement.gap)^2 ≤
    average I f C R n i rec L negate positive Measurement.verified *
      (((words I f C R n i L negate positive μ).map Option.isSome) true).toReal at h
  have success (p : PMF (Option (Bits (F.width n)))) : (p.map Option.isSome) true = ∑ x, p (some x) := by
    rw [PMF.map_apply,tsum_fintype,Fintype.sum_option]
    simp
  rw [success] at h ⊢
  rw [show (∑ x, words I f C R n i L negate positive μ (some x)) =
      (1/2 : ℝ≥0∞) * ∑ x, words I f C R n i L negate positive (forced I f C R n i rec true) (some x) by
        simp only [μ,word_atom I f C R n i rec L negate positive,Finset.mul_sum],
      ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at h
  simpa only [div_eq_mul_inv,one_mul,mul_comm (2 : ℝ)⁻¹] using h

end
end OwfCommit.RecordedSecond
