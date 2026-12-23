import V19BranchExecution

/-! The surviving no-hit mass of the actual stopped sender interaction. -/
namespace OwfCommit.V19SenderStopping

open TwoPhaseCommitment NativeSenderOpening PrefixExecution V19SenderPreKey
open V19BranchExecution V19KeyInjection
open scoped Classical ENNReal
noncomputable section

variable (A : Schedule) (n : ℕ)

/-- The bit that makes this copy a hit. The predicate sees the completed
public history before the answer and the announced digest. -/
abbrev Predicate := Fin (A.copies.count n) → Transcript → Message → Bool

/-- A hit requires an actual public branch answer matching the bit selected
from the pre-answer history and digest. -/
def hits (choose : Predicate A n) (i : Fin (A.copies.count n)) (t : Transcript) : Bool :=
  match t[answerAt A n i]? with
  | some (m, [b]) => b == choose i (t.take (answerAt A n i)) m
  | _ => false

def misses (choose : Predicate A n) (i : Fin (A.copies.count n)) (t : Transcript) : Bool :=
  match t[answerAt A n i]? with
  | some (m, [b]) => b != choose i (t.take (answerAt A n i)) m
  | _ => false

/-- Each indexed copy must have a public answer and the answer must miss. -/
def noHit (choose : Predicate A n) (k : ℕ) (t : Transcript) : Bool :=
  decide (∀ i : Fin (A.copies.count n), i.val < k → misses A n choose i t = true)

private theorem answerAt_eq (i : Fin (A.copies.count n)) :
    answerAt A n i = i.val * A.copies.span n + A.firstRounds n + 1 := rfl

private theorem beforeEnd (i : Fin (A.copies.count n)) :
    answerAt A n i + 1 ≤ (i.val+1)*A.copies.span n := by
  rw [answerAt_eq, Nat.succ_mul]
  have fit : A.firstRounds n + 2 ≤ A.copies.span n := by
    change A.firstRounds n + 2 ≤ A.firstRounds n + 3 + A.secondRounds n + 1
    omega
  omega

private theorem beforeStart {j i : Fin (A.copies.count n)} (prior : j.val < i.val) :
    answerAt A n j < i.val * A.copies.span n :=
  (Nat.lt_of_succ_le (beforeEnd A n j)).trans_le
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt prior))

private theorem noHit_append (choose : Predicate A n) (k : ℕ) (t extra : Transcript)
    (ready : ∀ i : Fin (A.copies.count n), i.val < k → answerAt A n i < t.length) :
    noHit A n choose k (t++extra) = noHit A n choose k t := by
  unfold noHit
  congr 1
  apply propext
  have same (i : Fin (A.copies.count n)) (hi : i.val < k) :
      misses A n choose i (t++extra) = misses A n choose i t := by
    unfold misses
    rw [List.getElem?_append_left (ready i hi), List.take_append_of_le_length (ready i hi).le]
  constructor <;> intro yes i hi
  · simpa only [same i hi] using yes i hi
  · simpa only [same i hi] using yes i hi

private def mass {X : Type} (μ : PMF X) (test : X → Bool) : ℝ≥0∞ := (μ.map test) true

private theorem mass_bind {X Y : Type} (μ : PMF X) (step : X → PMF Y) (test : Y → Bool) :
    mass (μ.bind step) test = ∑' x, μ x * mass (step x) test := by
  rw [mass, PMF.map_bind, PMF.bind_apply]
  rfl

private theorem mass_pure {X : Type} (x : X) (test : X → Bool) :
    mass (PMF.pure x) test = if test x then 1 else 0 := by
  cases value : test x <;> simp [mass, PMF.pure_map, value]

private theorem mass_map {X Y : Type} (μ : PMF X) (f : X → Y) (test : Y → Bool) :
    mass (μ.map f) test = mass μ (test ∘ f) := by
  simp only [mass, PMF.map_comp]

private theorem mass_const {X : Type} (μ : PMF X) (b : Bool) :
    mass μ (fun _ => b) = if b then 1 else 0 := by
  unfold mass
  rw [← PMF.bind_pure_comp, show PMF.pure ∘ (fun _ : X => b) = fun _ => PMF.pure b from rfl,
    PMF.bind_const]
  cases b <;> simp

private theorem mass_as_bind {X : Type} (μ : PMF X) (q : X → Bool) :
    mass μ q = mass (μ.bind (PMF.pure ∘ q)) id := by
  unfold mass
  rw [PMF.map_id, PMF.bind_pure_comp]

private theorem mass_congr_le {X : Type} (μ : PMF X) (p q : X → Bool)
    (imply : ∀ x ∈ μ.support, p x = true → q x = true) : mass μ p ≤ mass μ q := by
  simp only [mass, ← PMF.bind_pure_comp, PMF.bind_apply, Function.comp_apply]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hp : p x = true
  · by_cases supported : x ∈ μ.support
    · rw [hp, imply x supported hp]
    · have zero : μ x = 0 := not_ne_iff.mp (fun h => supported ((PMF.mem_support_iff _ _).2 h))
      simp [zero]
  · simp [Bool.eq_false_iff.2 hp]

private theorem mass_bind_le {X Y : Type} (μ : PMF X) (step : X → PMF Y)
    (p : Y → Bool) (q : X → Bool) (s : ℝ≥0∞)
    (row : ∀ x ∈ μ.support, mass (step x) p ≤ s * (if q x then 1 else 0)) :
    mass (μ.bind step) p ≤ s * mass μ q := by
  rw [mass_bind, mass_as_bind μ q]
  rw [mass_bind, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases supported : x ∈ μ.support
  · simp only [Function.comp_apply, mass_pure]
    calc
      _ ≤ μ x * (s * (if q x then 1 else 0)) := by
        gcongr
        exact row x supported
      _ = _ := by
        simp only [id_eq]
        ac_rfl
  · have zero : μ x = 0 := not_ne_iff.mp (fun h => supported ((PMF.mem_support_iff _ _).2 h))
    simp [zero]

variable (R : PublicStop.Rule) (C : Circuit)
private abbrev P := R.protocol A.copies.protocol
private abbrev F := process C (P A R) n (R.valid n)
private abbrev fixed (tape : Tape A n) := onTape C (P A R) n (R.valid n) tape
private abbrev Pos := PositionAt A n R C

/-- The no-hit flag on live sender positions. Public aborts carry zero mass. -/
def liveNoHit (choose : Predicate A n) (k : ℕ) : Option (PositionAt A n R C) → Bool :=
  fun o => o.any fun p => noHit A n choose k p.transcript

/-- Select the first hit using the same public answers and pre-answer rule.
The `none` outcome of the stopped process never contributes a hit. -/
def firstHit (choose : Predicate A n) (i : Fin (A.copies.count n)) : Option (PositionAt A n R C) → Bool :=
  fun o => o.any fun p => noHit A n choose i.val p.transcript && hits A n choose i p.transcript

@[simp] theorem liveNoHit_abort (choose : Predicate A n) (k : ℕ) :
    liveNoHit A n R C choose k none = false := rfl

@[simp] theorem firstHit_abort (choose : Predicate A n) (i : Fin (A.copies.count n)) :
    firstHit A n R C choose i none = false := rfl

private theorem fixed_tape (tape : Tape A n) (j : ℕ) {p : Pos A n R C}
    (supported : some p ∈ ((fixed A n R C tape).run j).support) : p.tape = tape := by
  induction j generalizing p with
  | zero =>
    change some p ∈ ((PMF.pure (start C (P A R) n tape)).map some).support at supported
    rw [PMF.pure_map, PMF.mem_support_pure_iff] at supported
    obtain rfl := Option.some.inj supported
    rfl
  | succ j ih =>
    obtain ⟨o, prior, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
    rcases o with _ | q
    · simp [Process.advance] at moved
    · change some p ∈ (((C.send j q.transcript q.control).run q.state).map
        (NativeSenderOpening.reply C (P A R) n (R.valid n) q)).support at moved
      obtain ⟨result, _, h⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
      rcases result with _ | ⟨m,c,ρ⟩
      · cases h
      · simp only [NativeSenderOpening.reply] at h
        split at h
        · obtain rfl := Option.some.inj h
          exact ih (p := q) prior
        · contradiction

private theorem fixed_length (tape : Tape A n) (j : ℕ) {p : Pos A n R C}
    (supported : some p ∈ ((fixed A n R C tape).run j).support) :
    p.transcript.length = j := by
  have actual : some p ∈ ((F A n R C).run j).support := by
    rw [run_mixture]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨tape,
      by rw [PMF.support_uniformOfFintype]; exact Set.mem_univ _, supported⟩
  exact ((reached_iff_support C (P A R) n (R.valid n) j p).mpr actual).length

private theorem late_mono (choose : Predicate A n) (k j d : ℕ)
    (ready : ∀ i : Fin (A.copies.count n), i.val < k → answerAt A n i < j) :
    mass ((F A n R C).run (j+d)) (liveNoHit A n R C choose k) ≤
      mass ((F A n R C).run j) (liveNoHit A n R C choose k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply le_trans _ ih
    change mass (((F A n R C).run (j+d)).bind ((F A n R C).advance (j+d))) _ ≤ _
    rw [← one_mul (mass ((F A n R C).run (j+d)) _)]
    apply mass_bind_le
    intro o supported
    rcases o with _ | p
    · simp [Process.advance, liveNoHit, mass_pure]
    · change mass (((C.send (j+d) p.transcript p.control).run p.state).map
          (NativeSenderOpening.reply C (P A R) n (R.valid n) p)) _ ≤ _
      change mass (((C.send (j+d) p.transcript p.control).run p.state).map _) _ ≤
        1 * (if noHit A n choose k p.transcript then 1 else 0)
      have len := ((reached_iff_support C (P A R) n (R.valid n) _ p).mpr supported).length
      have enough (i : Fin (A.copies.count n)) (hi : i.val < k) : answerAt A n i < p.transcript.length :=
        len ▸ (ready i hi).trans_le (Nat.le_add_right _ _)
      rw [one_mul, ← mass_const ((C.send (j+d) p.transcript p.control).run p.state), mass_map]
      apply mass_congr_le
      intro result _ yes
      rcases result with _ | ⟨m,c,ρ⟩
      · simp [NativeSenderOpening.reply, liveNoHit] at yes
      · by_cases h : R.valid n (exchange C (P A R) n p m) = true
        · simp only [Function.comp_apply, NativeSenderOpening.reply, h, ite_true, liveNoHit, Option.any_some] at yes
          simpa only [exchange, noHit_append A n choose k p.transcript _ enough] using yes
        · simp [Function.comp_apply, NativeSenderOpening.reply, h, liveNoHit] at yes

private def pendingMiss (choose : Predicate A n) (i : Fin (A.copies.count n)) (b : Bool) :
    Option (Digest C) → Bool
  | none => false
  | some (t,m,_) => noHit A n choose i.val t && (b != choose i t m)

private def pendingPast (choose : Predicate A n) (i : Fin (A.copies.count n)) :
    Option (Digest C) → Bool := fun o => o.any fun p => noHit A n choose i.val p.1

private theorem reply_miss (i : Fin (A.copies.count n)) (choose : Predicate A n)
    (normal : A.normal n = true) (p : Pos A n R C) (len : p.transcript.length = answerAt A n i)
    (m : Message) (yes : noHit A n choose (i.val+1) (exchange C (P A R) n p m) = true) :
    noHit A n choose i.val p.transcript = true ∧
      ((A.setup n).branch (A.copies.receiverTape n p.tape i) != choose i p.transcript m) = true := by
  have hits := of_decide_eq_true yes
  have ready (j : Fin (A.copies.count n)) (prior : j.val < i.val) : answerAt A n j < p.transcript.length := by
    rw [len, answerAt_eq A n i]
    exact (beforeStart A n prior).trans_le (by omega)
  have past : noHit A n choose i.val p.transcript = true := by
    rw [← noHit_append A n choose i.val p.transcript
      [(m, (P A R).reply n p.tape p.transcript m)] ready]
    exact decide_eq_true fun j h => hits j (h.trans (Nat.lt_succ_self _))
  refine ⟨past, ?_⟩
  have new := hits i (Nat.lt_succ_self _)
  have packet : (exchange C (P A R) n p m)[answerAt A n i]? =
      some (m, (P A R).reply n p.tape p.transcript m) := by
    unfold exchange
    rw [← len, List.getElem?_append_right le_rfl]
    simp
  have earlierWire : (exchange C (P A R) n p m).take (answerAt A n i) = p.transcript := by
    unfold exchange
    rw [← len, List.take_append_of_le_length le_rfl, List.take_length]
  let off := i.val * A.copies.span n
  have rest : p.transcript.length = off + A.firstRounds n + 1 := len.trans (answerAt_eq A n i)
  have off_le : off ≤ p.transcript.length := by omega
  let pre := p.transcript.take off
  let localWire := p.transcript.drop off
  have split : pre ++ localWire = p.transcript := List.take_append_drop _ _
  have answer := reply_at_answer A n i R normal p.tape pre localWire
    (by simp [pre, Nat.min_eq_left off_le, off]) (by simp [localWire]; omega) m
  rw [split] at answer
  unfold misses at new
  split at answer
  · simpa only [packet, earlierWire, answer] using new
  · simp [packet, answer] at new

private theorem fixed_step (i : Fin (A.copies.count n)) (choose : Predicate A n)
    (normal : A.normal n = true) (b : Bool) (z : Coins A n i) :
    mass ((fixed A n R C (force A n i b z)).run (answerAt A n i+1))
        (liveNoHit A n R C choose (i.val+1)) ≤
      mass (preAnswer A n i R C b z) (pendingMiss A n C choose i b) := by
  rw [Process.run, preAnswer, PMF.bind_map, mass_bind, mass_bind]
  apply ENNReal.tsum_le_tsum
  intro o
  by_cases supported : o ∈ ((fixed A n R C (force A n i b z)).run (answerAt A n i)).support
  · gcongr
    rcases o with _ | p
    · change mass (PMF.pure none) _ ≤ mass (PMF.pure none) _
      simp [mass_pure, pendingMiss, liveNoHit]
    · let send := (C.send (answerAt A n i) p.transcript p.control).run p.state
      change mass (send.map (NativeSenderOpening.reply C (P A R) n (R.valid n) p)) _ ≤
        mass (send.map (fun o => o.map fun out => (p.transcript,out.1,out.2))) _
      rw [mass_map, mass_map]
      apply mass_congr_le
      intro result _ yes
      rcases result with _ | ⟨m,c,ρ⟩
      · simp [Function.comp_apply, NativeSenderOpening.reply, liveNoHit] at yes
      · by_cases h : R.valid n (exchange C (P A R) n p m) = true
        · simp only [Function.comp_apply, NativeSenderOpening.reply, h, ite_true, liveNoHit, Option.any_some] at yes
          have pair := reply_miss A n R C i choose normal p
            (fixed_length A n R C (force A n i b z) _ supported) m yes
          rw [fixed_tape A n R C _ _ supported, (force_read A n i b z).2.1] at pair
          simpa [pendingMiss, Bool.and_eq_true] using pair
        · simp [Function.comp_apply, NativeSenderOpening.reply, h, liveNoHit] at yes
  · have zero : ((fixed A n R C (force A n i b z)).run (answerAt A n i)) o = 0 :=
      not_ne_iff.mp (fun h => supported ((PMF.mem_support_iff _ _).2 h))
    simp [zero]

private theorem fair_pending (i : Fin (A.copies.count n)) (choose : Predicate A n)
    (μ : PMF (Option (Digest C))) :
    mass ((PMF.uniformOfFintype Bool).bind fun b => μ.map (pendingMiss A n C choose i b)) id =
      (1/2 : ℝ≥0∞) * mass μ (pendingPast A n C choose i) := by
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) μ]
  rw [mass_bind, mass_as_bind μ (pendingPast A n C choose i), mass_bind, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro o
  have localEq : mass ((PMF.uniformOfFintype Bool).bind fun b =>
      PMF.pure (pendingMiss A n C choose i b o)) id =
        (1/2 : ℝ≥0∞) * mass (PMF.pure (pendingPast A n C choose i o)) id := by
    rw [mass_bind, tsum_fintype, Fintype.sum_bool, mass_pure]
    rcases o with _ | ⟨t,m,post⟩
    · simp [pendingMiss, pendingPast, mass_pure]
    · cases saved : noHit A n choose i.val t <;> cases picked : choose i t m <;>
        simp [pendingMiss, pendingPast, mass_pure, saved, picked, PMF.uniformOfFintype_apply, one_div]
  simp only [Function.comp_apply, localEq]
  ac_rfl

private theorem pending_bound (i : Fin (A.copies.count n)) (choose : Predicate A n) (z : Coins A n i) :
    mass (preAnswer A n i R C false z) (pendingPast A n C choose i) ≤
      mass ((fixed A n R C (force A n i false z)).run (answerAt A n i))
        (liveNoHit A n R C choose i.val) := by
  rw [preAnswer, PMF.bind_map, ← one_mul (mass ((fixed A n R C (force A n i false z)).run _) _)]
  apply mass_bind_le
  intro o _
  rcases o with _ | p
  · change mass (PMF.pure none) _ ≤ 1 * (if liveNoHit A n R C choose i.val none then 1 else 0)
    simp [pendingPast, liveNoHit, mass_pure]
  · let send := (C.send (answerAt A n i) p.transcript p.control).run p.state
    change mass (send.map fun o => o.map fun p' => (p.transcript,p'.1,p'.2)) _ ≤
      1 * (if noHit A n choose i.val p.transcript then 1 else 0)
    rw [one_mul, ← mass_const send, mass_map]
    apply mass_congr_le
    intro result _ yes
    rcases result with _ | ⟨m,c,ρ⟩
    · simp [pendingPast] at yes
    · exact yes

private theorem coin_mix (i : Fin (A.copies.count n)) (j : ℕ) :
    (F A n R C).run j = (PMF.uniformOfFintype (Coins A n i)).bind fun z =>
      (PMF.uniformOfFintype Bool).bind fun b => (fixed A n R C (force A n i b z)).run j := by
  rw [run_mixture]
  change ((PMF.uniformOfFintype (Tape A n)).bind fun tape => (fixed A n R C tape).run j) = _
  rw [← PermutationDecoder.map_uniform (coinLayout A n i).symm, PMF.bind_map,
    NativeTape.Reader.uniform_pair, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, force_is_layout]
  exact PMF.bind_comm _ _ _

private theorem before_mass (i : Fin (A.copies.count n)) (choose : Predicate A n)
    (normal : A.normal n = true) (z : Coins A n i) (b : Bool) :
    mass ((fixed A n R C (force A n i b z)).run (answerAt A n i)) (liveNoHit A n R C choose i.val) =
      mass ((fixed A n R C (force A n i false z)).run (answerAt A n i)) (liveNoHit A n R C choose i.val) := by
  let test := fun o : Option (Transcript × Private C) => o.any fun p => noHit A n choose i.val p.1
  have fromObs (c : Bool) : mass ((fixed A n R C (force A n i c z)).run (answerAt A n i))
      (liveNoHit A n R C choose i.val) =
      mass (((fixed A n R C (force A n i c z)).run (answerAt A n i)).map (observe C (P A R) n)) test := by
    rw [mass_map]
    congr 1
    funext o
    cases o <;> rfl
  rw [fromObs b, fromObs false, prefix_before A n i R C normal z b false _ le_rfl]

private theorem half_step (i : Fin (A.copies.count n)) (choose : Predicate A n) (normal : A.normal n = true) :
    mass ((F A n R C).run (answerAt A n i+1)) (liveNoHit A n R C choose (i.val+1)) ≤
      (1/2 : ℝ≥0∞) * mass ((F A n R C).run (answerAt A n i)) (liveNoHit A n R C choose i.val) := by
  rw [coin_mix A n R C i (answerAt A n i+1), coin_mix A n R C i (answerAt A n i),
    mass_bind, mass_bind, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro z
  rw [mul_left_comm _ _ _]
  gcongr
  have bound := pending_bound A n R C i choose z
  calc
    _ ≤ mass ((PMF.uniformOfFintype Bool).bind fun b =>
        (preAnswer A n i R C false z).map (pendingMiss A n C choose i b)) id := by
      rw [mass_bind, mass_bind]
      apply ENNReal.tsum_le_tsum
      intro b
      rw [mass_map]
      gcongr
      rw [← preAnswer_independent A n i R C normal z b false]
      exact fixed_step A n R C i choose normal b z
    _ = (1/2 : ℝ≥0∞) * mass (preAnswer A n i R C false z) (pendingPast A n C choose i) :=
      fair_pending A n C i choose _
    _ ≤ _ := by
      rw [mass_bind]
      simp_rw [before_mass A n R C i choose normal z]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      gcongr

/-- Unconditional mass of live runs that miss in the first `k` copies,
measured at the end of copy `k`. -/
def survivingMass (choose : Predicate A n) (k : ℕ) : ℝ≥0∞ :=
  mass ((F A n R C).run (k*A.copies.span n)) (liveNoHit A n R C choose k)

theorem survivingMass_succ (choose : Predicate A n) (normal : A.normal n = true)
    (i : Fin (A.copies.count n)) :
    survivingMass A n R C choose (i.val+1) ≤ (1/2 : ℝ≥0∞) * survivingMass A n R C choose i.val := by
  unfold survivingMass
  have after := beforeEnd A n i
  have late := late_mono A n R C choose (i.val+1) (answerAt A n i+1)
    ((i.val+1)*A.copies.span n-(answerAt A n i+1)) (fun j hj => by
      by_cases same : j = i
      · subst j
        omega
      · have prior : j.val < i.val := by
          have different : j.val ≠ i.val := fun eq => same (Fin.ext eq)
          omega
        have earlier := beforeStart A n prior
        rw [answerAt_eq A n i]
        omega)
  rw [Nat.add_sub_of_le after] at late
  refine late.trans ((half_step A n R C i choose normal).trans ?_)
  gcongr
  simpa only [answerAt_eq, Nat.add_assoc] using
    late_mono A n R C choose i.val (i.val*A.copies.span n) (A.firstRounds n+1)
      (fun _ h => beforeStart A n h)

theorem survivingMass_le (choose : Predicate A n) (normal : A.normal n = true) (k : ℕ)
    (count : k ≤ A.copies.count n) : survivingMass A n R C choose k ≤ (1/2 : ℝ≥0∞)^k := by
  induction k with
  | zero => simpa only [pow_zero, survivingMass, mass] using PMF.coe_le_one _ true
  | succ k ih =>
    let i : Fin (A.copies.count n) := ⟨k, count⟩
    refine (survivingMass_succ A n R C choose normal i).trans ?_
    rw [pow_succ, mul_comm ((1/2 : ℝ≥0∞)^k)]
    gcongr
    exact ih (Nat.le_of_succ_le count)

/-- The original stopped sender run contributes at most `2⁻ˢ` mass from
complete histories that miss at each of its `s` fair branch answers. -/
theorem complete_noHit_le (choose : Predicate A n) (normal : A.normal n = true) :
    ((run C (R.protocol A.copies.protocol) n (R.valid n)).map (liveNoHit A n R C choose (A.copies.count n))) true ≤
      (1/2 : ℝ≥0∞)^(A.copies.count n) := by
  have rounds : (P A R).rounds n = A.copies.count n*A.copies.span n := by
    change (if A.normal n then A.copies.count n*A.copies.span n else 1) = _
    simp [normal]
  change mass ((F A n R C).run ((P A R).rounds n)) _ ≤ _
  rw [rounds]
  exact survivingMass_le A n R C choose normal _ le_rfl

end
end OwfCommit.V19SenderStopping
