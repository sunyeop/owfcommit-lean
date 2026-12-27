import OwfCommit.Protocol.BranchExecution

/-! Private recording outcomes in the actual causal sender interaction. -/
namespace OwfCommit.PrivateStopping

open TwoPhaseCommitment NativeSenderOpening PrefixExecution ProverInstruments
open BranchExecution KeyInjection
open scoped Classical ENNReal
noncomputable section

/-- A private classical record and its physical instrument. The sender sees
its own control and the resulting quantum register. It does not receive the
recording outcome. -/
structure Recording (C : Circuit) where
  Memory : Type
  initial : Memory
  capture : ℕ → Transcript → C.Control → Memory → Action Memory C.memory
  /-- A private operation after the sender fixes its packet, before the receiver replies. -/
  postSend : Option (ℕ → Transcript → Message → C.Control → Memory → Action Memory C.memory) := none

variable {C : Circuit} (D : Recording C)

structure Row where
  transcript : Transcript
  control : C.Control
  state : State C.memory
  memory : D.Memory

structure Emission where
  digest : Message
  control : C.Control
  state : State C.memory
  memory : D.Memory

/-- Apply the recording instrument, then call the original sender on its
posterior. The recorder's message is private and never sent on the wire. -/
def emitBefore (j : ℕ) (p : Row D) : PMF (Option (Emission D)) :=
  ((D.capture j p.transcript p.control p.memory).run p.state).bind fun
  | none => PMF.pure none
  | some (_, mem, state) => ((C.send j p.transcript p.control).run state).map fun o =>
    o.map fun (m,c,s) => ⟨m,c,s,mem⟩

/-- Apply the second instrument to the actual posterior of the emitted
packet. Its output cannot replace the packet or the sender's control. -/
def afterEmission (j : ℕ) (p : Row D)
    (op : ℕ → Transcript → Message → C.Control → D.Memory → Action D.Memory C.memory) :
    Option (Emission D) → PMF (Option (Emission D))
  | none => PMF.pure none
  | some e => ((op j p.transcript e.digest e.control e.memory).run e.state).map fun out =>
      out.map fun (_,mem,s) => ⟨e.digest,e.control,s,mem⟩

def emit (j : ℕ) (p : Row D) : PMF (Option (Emission D)) :=
  match D.postSend with
  | none => emitBefore D j p
  | some op => (emitBefore D j p).bind (afterEmission D j p op)

theorem emit_of_no_post (without : D.postSend = none) (j : ℕ) (p : Row D) :
    emit D j p = emitBefore D j p := by rw [emit,without]

private theorem action_finite {M : Type} {d : ℕ} (a : Action M d) (s : State d) :
    (a.run s).support.Finite := by
  rw [Action.run,PMF.support_map]
  exact (Set.toFinite _).image _

/-- Even on an infinite space of possible density operators, each reached
state has only finitely many successors from these three finite instruments. -/
theorem finite_emissions (j : ℕ) (p : Row D) : (emit D j p).support.Finite := by
  have before : (emitBefore D j p).support.Finite := by
    rw [emitBefore,PMF.support_bind]
    apply (action_finite _ _).biUnion
    rintro (_ | ⟨m,mem,s⟩) _
    · rw [PMF.support_pure]; exact Set.finite_singleton _
    · rw [PMF.support_map]; exact (action_finite _ _).image _
  cases h : D.postSend with
  | none => rwa [emit,h]
  | some op =>
    rw [emit,h,PMF.support_bind]
    apply before.biUnion
    rintro (_ | e) _
    · rw [afterEmission,PMF.support_pure]; exact Set.finite_singleton _
    · rw [afterEmission,PMF.support_map]; exact (action_finite _ _).image _

variable (A : Schedule) (n : ℕ) (R : PublicStop.Rule)

/-- The hit bit is determined before the receiver's answer by the public
history, digest, and private classical record. -/
abbrev Predicate := Fin (A.copies.count n) → Transcript → Message → D.Memory → Bool

abbrev Active := Fin (A.copies.count n) → Bool

private abbrev P := R.protocol A.copies.protocol

def first : Row D := ⟨[], C.control, C.initial, D.initial⟩

def wire (tape : Tape A n) (t : Transcript) (m : Message) : Message :=
  (P A R).reply n tape t m

def answer (t : Transcript) (o : Emission D) (r : Message) : Option (Row D) :=
  let t' := t ++ [(o.digest,r)]
  if R.valid n t' then some ⟨t',o.control,o.state,o.memory⟩ else none

private theorem answerAt_eq (i : Fin (A.copies.count n)) :
    answerAt A n i = i.val * A.copies.span n + A.firstRounds n + 1 := rfl

private theorem answerAt_injective : Function.Injective (answerAt A n) := by
  intro i j equal
  by_contra different
  have positive : 0 < A.copies.span n := Nat.zero_lt_succ _
  have neq : i.val ≠ j.val := fun h => different (Fin.ext h)
  rcases lt_or_gt_of_ne neq with lt | gt
  · have := Nat.mul_lt_mul_of_pos_right lt positive
    rw [answerAt_eq, answerAt_eq] at equal
    omega
  · have := Nat.mul_lt_mul_of_pos_right gt positive
    rw [answerAt_eq, answerAt_eq] at equal
    omega

def scheduled (j : ℕ) : Option (Fin (A.copies.count n)) :=
  if h : ∃ i, answerAt A n i = j then some h.choose else none

theorem scheduled_some {j : ℕ} {i : Fin (A.copies.count n)}
    (h : scheduled A n j = some i) : answerAt A n i = j := by
  unfold scheduled at h
  split at h
  · rename_i existsCopy
    rw [← Option.some.inj h]
    exact existsCopy.choose_spec
  · contradiction

theorem scheduled_answer (i : Fin (A.copies.count n)) :
    scheduled A n (answerAt A n i) = some i := by
  have yes : ∃ k, answerAt A n k = answerAt A n i := ⟨i,rfl⟩
  simp only [scheduled, dite_eq_left yes]
  exact congrArg some (answerAt_injective A n yes.choose_spec)

def gate (choose : Predicate D A n) (j : ℕ) (t : Transcript)
    (o : Emission D) (r : Message) (active : Active A n := fun _ => true) : Bool :=
  match scheduled A n j with
  | none => true
  | some i =>
    if active i then
      match r with
      | [b] => b != choose i t o.digest o.memory
      | _ => false
    else true

def next (choose : Predicate D A n) (tape : Tape A n) (j : ℕ) (p : Row D)
    (out : Option (Emission D)) (active : Active A n := fun _ => true) : Option (Row D × Bool) :=
  match out with
  | none => none
  | some e =>
    let r := wire A n R tape p.transcript e.digest
    (answer D n R p.transcript e r).map fun q => (q, gate D A n choose j p.transcript e r active)

def keep : Option (Row D × Bool) → Option (Row D)
  | none => none
  | some (p,b) => if b then some p else none

private def runStep (tape : Tape A n) (p : Row D) : Option (Emission D) → Option (Row D)
  | none => none
  | some e => answer D n R p.transcript e (wire A n R tape p.transcript e.digest)

/-- The full physical execution of the recorded sender under one tape. -/
def physical (tape : Tape A n) : Process (Row D) where
  initial := PMF.pure (first D)
  step j p := (emit D j p).map (runStep D A n R tape p)

private def accumulate (old : Bool) : Option (Row D × Bool) → Option (Row D × Bool) :=
  Option.map fun (p,b) => (p,old && b)

/-- Add an analysis flag to the same physical execution. The flag is never
passed into the private instrument, the sender, or the receiver. -/
def tracked (choose : Predicate D A n) (tape : Tape A n)
    (active : Active A n := fun _ => true) : Process (Row D × Bool) where
  initial := PMF.pure (first D,true)
  step j p := (emit D j p.1).map (fun o => accumulate D p.2 (next D A n R choose tape j p.1 o active))

/-- Retain original weights and send any hit or abort to the failure outcome. -/
def pruned (choose : Predicate D A n) (tape : Tape A n)
    (active : Active A n := fun _ => true) : Process (Row D) where
  initial := PMF.pure (first D)
  step j p := (emit D j p).map (fun o => keep D (next D A n R choose tape j p o active))

private theorem project_run {X Y : Type} (F : Process X) (G : Process Y)
    (report : Option X → Option Y)
    (start : (F.run 0).map report = G.run 0)
    (step : ∀ j x, (F.advance j x).map report = G.advance j (report x)) (j : ℕ) :
    (F.run j).map report = G.run j := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [Process.run, Process.run, ← ih, PMF.map_bind, PMF.bind_map]
    simp only [step]
    rfl

/-- Erasing the flag gives the same physical recorded run, even on paths
that have already hit. -/
theorem tracked_physical (choose : Predicate D A n) (tape : Tape A n) (j : ℕ)
    (active : Active A n := fun _ => true) :
    ((tracked D A n R choose tape active).run j).map (Option.map Prod.fst) = (physical D A n R tape).run j := by
  apply project_run
  · simp [tracked, physical, Process.run, PMF.pure_map]
  · rintro k (_ | ⟨p,b⟩)
    · simp [Process.advance, PMF.pure_map]
    · simp only [Process.advance, tracked, physical, PMF.map_comp]
      congr 1
      funext o
      cases o with
      | none => rfl
      | some e =>
        cases accepts : answer D n R p.transcript e (wire A n R tape p.transcript e.digest) <;>
          simp [Function.comp_apply, next, runStep, accumulate, accepts]

/-- Erasing all hit records gives the pruned run with the same subnormalized
weight. No conditional state of the unrecorded game is used. -/
theorem tracked_keep (choose : Predicate D A n) (tape : Tape A n) (j : ℕ)
    (active : Active A n := fun _ => true) :
    ((tracked D A n R choose tape active).run j).map (keep D) = (pruned D A n R choose tape active).run j := by
  apply project_run
  · simp [tracked, pruned, Process.run, PMF.pure_map, keep]
  · rintro k (_ | ⟨p,b⟩)
    · simp [Process.advance, PMF.pure_map, keep]
    · cases b
      · simp only [Process.advance, tracked, keep, Bool.false_eq_true, ite_false, PMF.map_comp]
        have zero : keep D ∘ (fun o => accumulate D false (next D A n R choose tape k p o active)) = fun _ => none := by
          funext o
          cases h : next D A n R choose tape k p o active with
          | none => simp [keep, accumulate, h]
          | some row => simp [keep, accumulate, h]
        rw [zero]
        exact PMF.map_const _ _
      · simp only [Process.advance, tracked, pruned, keep, ite_true, PMF.map_comp]
        congr 1
        funext o
        cases h : next D A n R choose tape k p o active with
        | none => simp [accumulate, keep, h]
        | some row => simp [accumulate, keep, h]

variable (active : Active A n)

private theorem pruned_length (choose : Predicate D A n) (tape : Tape A n) (j : ℕ) {p : Row D}
    (supported : some p ∈ ((pruned D A n R choose tape active).run j).support) : p.transcript.length = j := by
  induction j generalizing p with
  | zero =>
    change some p ∈ ((PMF.pure (first D)).map some).support at supported
    rw [PMF.pure_map, PMF.mem_support_pure_iff] at supported
    obtain rfl := Option.some.inj supported
    rfl
  | succ j ih =>
    obtain ⟨prior, hs, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
    rcases prior with _ | q
    · simp [Process.advance] at hm
    · change some p ∈ ((emit D j q).map (fun o => keep D (next D A n R choose tape j q o active))).support at hm
      obtain ⟨out, _, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      rcases out with _ | e
      · cases eq
      · have priorLen := ih hs
        let r := wire A n R tape q.transcript e.digest
        let t := q.transcript ++ [(e.digest,r)]
        have replay : answer D n R q.transcript e r =
            if R.valid n t then some ⟨t,e.control,e.state,e.memory⟩ else none := rfl
        change keep D ((answer D n R q.transcript e r).map
          (fun q' => (q', gate D A n choose j q.transcript e r active))) = some p at eq
        rw [replay] at eq
        split at eq
        · simp only [Option.map_some, keep] at eq
          split at eq
          · obtain rfl := Option.some.inj eq
            simp [t, priorLen]
          · contradiction
        · simp [keep] at eq

private theorem pruned_before (choose : Predicate D A n) (normal : A.normal n = true)
    (i : Fin (A.copies.count n)) (z : Coins A n i) (b c : Bool) (j : ℕ) (early : j ≤ answerAt A n i) :
    (pruned D A n R choose (force A n i b z) active).run j =
      (pruned D A n R choose (force A n i c z) active).run j := by
  induction j with
  | zero => simp only [Process.run, pruned]
  | succ j ih =>
    let B := pruned D A n R choose (force A n i b z) active
    let G := pruned D A n R choose (force A n i c z) active
    let μ := B.run j
    have prefixLaw : μ = G.run j := ih (Nat.le_of_succ_le early)
    change μ.bind (B.advance j) = (G.run j).bind (G.advance j)
    rw [← prefixLaw]
    apply (PMF.bindOnSupport_eq_bind μ (B.advance j)).symm.trans
    refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ (G.advance j))
    apply congrArg (PMF.bindOnSupport μ)
    funext o supported
    rcases o with _ | p
    · simp only [Process.advance]
    · have size := pruned_length D A n R active choose (force A n i b z) j supported
      have before : p.transcript.length < answerAt A n i := size ▸ early
      change (emit D j p).map (fun o => keep D (next D A n R choose (force A n i b z) j p o active)) =
        (emit D j p).map (fun o => keep D (next D A n R choose (force A n i c z) j p o active))
      congr 1
      funext out
      rcases out with _ | e
      · rfl
      · have same := reply_before A n i R normal z b c p.transcript before e.digest
        change wire A n R (force A n i b z) p.transcript e.digest =
          wire A n R (force A n i c z) p.transcript e.digest at same
        simp only [next, same]

private def live {X : Type} (μ : PMF (Option X)) : ℝ≥0∞ := (μ.map Option.isSome) true

private theorem live_bind {X Y : Type} (μ : PMF X) (step : X → PMF (Option Y)) :
    live (μ.bind step) = ∑' x, μ x * live (step x) := by
  rw [live, PMF.map_bind, PMF.bind_apply]
  rfl

private theorem live_map {X Y : Type} (μ : PMF X) (f : X → Option Y) :
    live (μ.map f) = (μ.map (Option.isSome ∘ f)) true := by
  simp only [live, PMF.map_comp]

private theorem live_pure_none {X : Type} : live (PMF.pure (none : Option X)) = 0 := by
  simp [live, PMF.pure_map]

private theorem live_le_one {X : Type} (μ : PMF (Option X)) : live μ ≤ 1 := PMF.coe_le_one _ _

private theorem live_scaled {X : Type} (μ : PMF X) (L H : X → PMF (Option (Row D)))
    (s : ℝ≥0∞) (bound : ∀ x ∈ μ.support, live (L x) ≤ s * live (H x)) :
    live (μ.bind L) ≤ s * live (μ.bind H) := by
  rw [live_bind, live_bind, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases supported : x ∈ μ.support
  · rw [mul_left_comm s]
    gcongr
    exact bound x supported
  · have zero : μ x = 0 := not_ne_iff.mp (fun h => supported ((PMF.mem_support_iff _ _).2 h))
    simp [zero]

private theorem live_scaled_pure (μ : PMF (Option (Row D)))
    (step : Option (Row D) → PMF (Option (Row D))) (s : ℝ≥0∞)
    (bound : ∀ x ∈ μ.support, live (step x) ≤ s * live (PMF.pure x)) :
    live (μ.bind step) ≤ s * live μ := by
  simpa only [PMF.bind_pure] using live_scaled D μ step PMF.pure s bound

private theorem live_uniform {X : Type} (ν : PMF X) (step : X → PMF (Option (Row D)))
    (s : ℝ≥0∞) (bound : ∀ x, live (step x) ≤ s) : live (ν.bind step) ≤ s := by
  rw [live_bind, ← one_mul s, ← ν.tsum_coe, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro x
  gcongr
  exact bound x

private theorem gate_miss (choose : Predicate D A n) (normal : A.normal n = true)
    (i : Fin (A.copies.count n)) (selected : active i = true) (z : Coins A n i) (b : Bool) (p : Row D)
    (atAnswer : p.transcript.length = answerAt A n i) (e : Emission D)
    (yes : (keep D (next D A n R choose (force A n i b z) (answerAt A n i) p (some e) active)).isSome = true) :
    (b != choose i p.transcript e.digest e.memory) = true := by
  let off := i.val * A.copies.span n
  have rest : p.transcript.length = off + A.firstRounds n + 1 := atAnswer.trans (answerAt_eq A n i)
  have off_le : off ≤ p.transcript.length := by omega
  let pre := p.transcript.take off
  let localWire := p.transcript.drop off
  have split : pre ++ localWire = p.transcript := List.take_append_drop _ _
  have actual := reply_at_answer A n i R normal (force A n i b z) pre localWire
    (by simp [pre, Nat.min_eq_left off_le, off]) (by simp [localWire]; omega) e.digest
  rw [split, (force_read A n i b z).2.1] at actual
  change (keep D ((answer D n R p.transcript e (wire A n R (force A n i b z) p.transcript e.digest)).map _)).isSome =
    true at yes
  cases state : answer D n R p.transcript e (wire A n R (force A n i b z) p.transcript e.digest) with
  | none => simp [state, keep] at yes
  | some q =>
    simp only [state, Option.map_some, keep] at yes
    have result : gate D A n choose (answerAt A n i) p.transcript e
        (wire A n R (force A n i b z) p.transcript e.digest) active = true := by
      by_contra no
      simp [no] at yes
    change wire A n R (force A n i b z) p.transcript e.digest = _ at actual
    unfold gate at result
    rw [scheduled_answer, actual] at result
    split at actual
    · rename_i ok
      simpa only [ok, selected, ite_true] using result
    · rename_i bad
      simp [bad, selected] at result

private theorem row_half (choose : Predicate D A n) (normal : A.normal n = true)
    (i : Fin (A.copies.count n)) (selected : active i = true) (z : Coins A n i) (p : Row D)
    (atAnswer : p.transcript.length = answerAt A n i) :
    live ((PMF.uniformOfFintype Bool).bind fun b =>
      (pruned D A n R choose (force A n i b z) active).step (answerAt A n i) p) ≤ (1/2 : ℝ≥0∞) := by
  change live ((PMF.uniformOfFintype Bool).bind fun b =>
    (emit D (answerAt A n i) p).map (fun o => keep D
      (next D A n R choose (force A n i b z) (answerAt A n i) p o active))) ≤ _
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (emit D (answerAt A n i) p)]
  apply live_uniform
  intro o
  rw [live_bind, tsum_fintype, Fintype.sum_bool]
  simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rcases o with _ | e
  · simp [next, keep, live_pure_none]
  · let pick := choose i p.transcript e.digest e.memory
    have fail : (keep D (next D A n R choose (force A n i pick z) (answerAt A n i) p (some e) active)).isSome = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have bad := gate_miss D A n R active choose normal i selected z pick p atAnswer e yes
      simp [pick] at bad
    have empty : keep D (next D A n R choose (force A n i pick z) (answerAt A n i) p (some e) active) = none :=
      Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp fail)
    cases eq : pick
    · change (2 : ℝ≥0∞)⁻¹ * _ + (2 : ℝ≥0∞)⁻¹ * _ ≤ _
      simp only [eq] at empty
      rw [empty, live_pure_none, mul_zero, add_zero, one_div]
      calc
        _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := by
          gcongr
          exact live_le_one _
        _ = _ := mul_one _
    · change (2 : ℝ≥0∞)⁻¹ * _ + (2 : ℝ≥0∞)⁻¹ * _ ≤ _
      simp only [eq] at empty
      rw [empty, live_pure_none, mul_zero, zero_add, one_div]
      calc
        _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := by
          gcongr
          exact live_le_one _
        _ = _ := mul_one _

/-- The actual fair receiver tape is sampled once. Each missed filter carries
the original weights from the privately recorded interaction. -/
def noHitMass (choose : Predicate D A n) (j : ℕ)
    (active : Active A n := fun _ => true) : ℝ≥0∞ :=
  live ((PMF.uniformOfFintype (Tape A n)).bind fun tape => (pruned D A n R choose tape active).run j)

private theorem coin_mix (i : Fin (A.copies.count n)) (L : Tape A n → PMF (Option (Row D))) :
    ((PMF.uniformOfFintype (Tape A n)).bind L) = (PMF.uniformOfFintype (Coins A n i)).bind fun z =>
      (PMF.uniformOfFintype Bool).bind fun b => L (force A n i b z) := by
  rw [← PermutationDecoder.map_uniform (coinLayout A n i).symm, PMF.bind_map,
    NativeTape.Reader.uniform_pair, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, force_is_layout]
  exact PMF.bind_comm _ _ _

theorem noHit_mono (choose : Predicate D A n) (j d : ℕ) :
    noHitMass D A n R choose (j+d) active ≤ noHitMass D A n R choose j active := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply le_trans _ ih
    unfold noHitMass
    suffices scaled : live ((PMF.uniformOfFintype (Tape A n)).bind fun tape =>
        (pruned D A n R choose tape active).run (j + (d+1))) ≤
        1 * live ((PMF.uniformOfFintype (Tape A n)).bind fun tape =>
          (pruned D A n R choose tape active).run (j+d)) by simpa only [one_mul] using scaled
    apply live_scaled D
    intro tape _
    change live (((pruned D A n R choose tape active).run (j+d)).bind
      ((pruned D A n R choose tape active).advance (j+d))) ≤ _
    apply live_scaled_pure D
    rintro (_ | p) _
    · simp [Process.advance, live_pure_none]
    · change live ((pruned D A n R choose tape active).step (j+d) p) ≤ 1 * live (PMF.pure (some p))
      have unit : live (PMF.pure (some p)) = 1 := by simp [live, PMF.pure_map]
      rw [unit, one_mul]
      exact live_le_one _

private theorem half_step (choose : Predicate D A n) (normal : A.normal n = true)
    (i : Fin (A.copies.count n)) (selected : active i = true) :
    noHitMass D A n R choose (answerAt A n i+1) active ≤
      (1/2 : ℝ≥0∞) * noHitMass D A n R choose (answerAt A n i) active := by
  unfold noHitMass
  rw [coin_mix D A n i, coin_mix D A n i]
  apply live_scaled
  intro z _
  let μ := (pruned D A n R choose (force A n i false z) active).run (answerAt A n i)
  have eq (b : Bool) : (pruned D A n R choose (force A n i b z) active).run (answerAt A n i) = μ :=
    pruned_before D A n R active choose normal i z b false _ le_rfl
  simp only [Process.run]
  simp_rw [eq]
  rw [PMF.bind_const, PMF.bind_comm (PMF.uniformOfFintype Bool) μ]
  apply live_scaled_pure D
  rintro (_ | p) supported
  · simp [Process.advance, PMF.bind_const, live_pure_none]
  · simp only [Process.advance, live, PMF.pure_map, Option.isSome_some, PMF.pure_apply_self, mul_one]
    change live _ ≤ (1/2 : ℝ≥0∞)
    exact row_half D A n R active choose normal i selected z p
      (pruned_length D A n R active choose (force A n i false z) _ supported)

private theorem copy_half (choose : Predicate D A n) (normal : A.normal n = true)
    (i : Fin (A.copies.count n)) (selected : active i = true) :
    noHitMass D A n R choose ((i.val+1)*A.copies.span n) active ≤
      (1/2 : ℝ≥0∞) * noHitMass D A n R choose (i.val*A.copies.span n) active := by
  have atEnd : answerAt A n i+1 ≤ (i.val+1)*A.copies.span n := by
    rw [answerAt_eq, Nat.succ_mul]
    have fit : A.firstRounds n+2 ≤ A.copies.span n := by
      change A.firstRounds n+2 ≤ A.firstRounds n+3+A.secondRounds n+1
      omega
    omega
  have late := noHit_mono D A n R active choose (answerAt A n i+1) ((i.val+1)*A.copies.span n-(answerAt A n i+1))
  rw [Nat.add_sub_of_le atEnd] at late
  refine late.trans ((half_step D A n R active choose normal i selected).trans ?_)
  gcongr
  simpa only [answerAt_eq, Nat.add_assoc] using
    noHit_mono D A n R active choose (i.val*A.copies.span n) (A.firstRounds n+1)

theorem noHitMass_le (choose : Predicate D A n) (normal : A.normal n = true) (k : ℕ)
    (count : k ≤ A.copies.count n) :
    noHitMass D A n R choose (k*A.copies.span n) ≤ (1/2 : ℝ≥0∞)^k := by
  induction k with
  | zero => simpa only [pow_zero, noHitMass] using live_le_one _
  | succ k ih =>
    let i : Fin (A.copies.count n) := ⟨k,count⟩
    refine (copy_half D A n R (fun _ => true) choose normal i rfl).trans ?_
    rw [pow_succ, mul_comm ((1/2 : ℝ≥0∞)^k)]
    gcongr
    exact ih (Nat.le_of_succ_le count)

/-- The active copies strictly before the given copy boundary. -/
def activeSlots (active : Active A n) (k : ℕ) : Finset (Fin (A.copies.count n)) :=
  Finset.univ.filter fun i => active i = true ∧ i.val < k

private theorem activeSlots_succ (i : Fin (A.copies.count n)) :
    activeSlots A n active (i.val+1) =
      if active i then insert i (activeSlots A n active i.val) else activeSlots A n active i.val := by
  ext j
  by_cases same : j = i
  · subst j
    cases selected : active i <;> simp [activeSlots, selected]
  · have order : j ≤ i ↔ j < i := ⟨fun h => lt_of_le_of_ne h same, le_of_lt⟩
    cases active i <;> simp [activeSlots, same, order]

/-- Only active answers contribute a factor of one half. The other copies
continue with their original recording, sender, and receiver operations. -/
theorem noHitMass_le_active (choose : Predicate D A n) (normal : A.normal n = true) (k : ℕ)
    (count : k ≤ A.copies.count n) :
    noHitMass D A n R choose (k*A.copies.span n) active ≤ (1/2 : ℝ≥0∞)^(activeSlots A n active k).card := by
  induction k with
  | zero => simpa [noHitMass, activeSlots] using live_le_one _
  | succ k ih =>
    let i : Fin (A.copies.count n) := ⟨k,count⟩
    change noHitMass D A n R choose ((i.val+1)*A.copies.span n) active ≤
      (1/2 : ℝ≥0∞)^(activeSlots A n active (i.val+1)).card
    rw [activeSlots_succ A n active i]
    cases selected : active i with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have same := noHit_mono D A n R active choose (i.val*A.copies.span n) (A.copies.span n)
      rw [← Nat.succ_mul] at same
      exact same.trans (ih (Nat.le_of_succ_le count))
    | true =>
      simp only [ite_true]
      have fresh : i ∉ activeSlots A n active i.val := by simp [activeSlots]
      rw [Finset.card_insert_of_notMem fresh, pow_succ, mul_comm _ (1/2 : ℝ≥0∞)]
      refine (copy_half D A n R active choose normal i selected).trans ?_
      gcongr
      exact ih (Nat.le_of_succ_le count)

/-- The actual privately recorded interaction with its additional analysis flag. -/
def fairRun (choose : Predicate D A n) (active : Active A n := fun _ => true) :
    PMF (Option (Row D × Bool)) :=
  (PMF.uniformOfFintype (Tape A n)).bind fun tape => (tracked D A n R choose tape active).run ((P A R).rounds n)

/-- Erasing the analysis flag recovers the full interaction with its physical
recording instrument and original fair tape. -/
theorem fairRun_physical (choose : Predicate D A n) (active : Active A n := fun _ => true) :
    (fairRun D A n R choose active).map (Option.map Prod.fst) =
      (PMF.uniformOfFintype (Tape A n)).bind fun tape => (physical D A n R tape).run ((P A R).rounds n) := by
  unfold fairRun
  rw [PMF.map_bind]
  simp_rw [tracked_physical D A n R choose _ _ active]

/-- The event of remaining live and missing every scheduled answer has the
same mass as pruning hit rows at their physical answer times. -/
theorem fairRun_noHit (choose : Predicate D A n) (active : Active A n := fun _ => true) :
    ((fairRun D A n R choose active).map (fun o => o.any Prod.snd)) true =
      noHitMass D A n R choose ((P A R).rounds n) active := by
  unfold noHitMass fairRun live
  have erased : (fun o : Option (Row D × Bool) => o.any Prod.snd) = Option.isSome ∘ keep D := by
    funext o
    rcases o with _ | ⟨p,b⟩
    · rfl
    · cases b <;> rfl
  rw [erased, ← PMF.map_comp, PMF.map_bind]
  simp_rw [tracked_keep D A n R choose _ _ active]

/-- The private recorder's original Born weights yield an unconditional
no-hit tail of at most `2⁻ˢ`. Aborted histories contribute zero. -/
theorem complete_noHit_le (choose : Predicate D A n) (normal : A.normal n = true) :
    ((fairRun D A n R choose).map (fun o => o.any Prod.snd)) true ≤ (1/2 : ℝ≥0∞)^(A.copies.count n) := by
  rw [fairRun_noHit]
  have rounds : (P A R).rounds n = A.copies.count n*A.copies.span n := by
    change (if A.normal n then A.copies.count n*A.copies.span n else 1) = _
    simp [normal]
  rw [rounds]
  exact noHitMass_le D A n R choose normal _ le_rfl

/-- The complete private interaction misses every active answer with mass
at most `2⁻ˢ`, where `s` is the number of active copies. -/
theorem complete_noHit_le_active (choose : Predicate D A n) (normal : A.normal n = true) :
    ((fairRun D A n R choose active).map (fun o => o.any Prod.snd)) true ≤
      (1/2 : ℝ≥0∞)^((Finset.univ.filter fun i => active i = true).card) := by
  rw [fairRun_noHit D A n R choose active]
  have rounds : (P A R).rounds n = A.copies.count n*A.copies.span n := by
    change (if A.normal n then A.copies.count n*A.copies.span n else 1) = _
    simp [normal]
  rw [rounds]
  have all : activeSlots A n active (A.copies.count n) = Finset.univ.filter (fun i => active i = true) := by
    ext i
    simp [activeSlots]
  rw [← all]
  exact noHitMass_le_active D A n R active choose normal _ le_rfl

/-- Activate the repetitions belonging to one public threshold component. -/
def componentActive (component : Fin (A.componentsPred n+1)) : Active A n :=
  fun i => decide ((A.copies.pair n i).1 = component)

theorem componentActive_count (component : Fin (A.componentsPred n+1)) :
    (Finset.univ.filter (fun i => componentActive A n component i = true)).card = A.repetitionsPred n+1 := by
  let S := Finset.univ.filter (fun i => componentActive A n component i = true)
  let E : ↥S ≃ Fin (A.repetitionsPred n+1) := {
    toFun i := (A.copies.pair n i.val).2
    invFun j := ⟨(A.copies.pair n).symm (component,j), by
      simp [S, componentActive]
      rfl⟩
    left_inv i := by
      apply Subtype.ext
      apply (A.copies.pair n).injective
      rw [Equiv.apply_symm_apply]
      have selected : (A.copies.pair n i.val).1 = component := by
        simpa [S, componentActive] using i.property
      exact Prod.ext selected.symm rfl
    right_inv j := by simp }
  rw [← Fintype.card_fin (A.repetitionsPred n+1)]
  exact (Fintype.card_coe S).symm.trans (Fintype.card_congr E)

/-- Missing all repetitions of one threshold component has mass at most
`2⁻ˢ`, with `s` its repetition count. Other components still execute. -/
theorem complete_noHit_le_component (choose : Predicate D A n) (normal : A.normal n = true)
    (component : Fin (A.componentsPred n+1)) :
    ((fairRun D A n R choose (componentActive A n component)).map (fun o => o.any Prod.snd)) true ≤
      (1/2 : ℝ≥0∞)^(A.repetitionsPred n+1) := by
  rw [← componentActive_count A n component]
  exact complete_noHit_le_active D A n R (componentActive A n component) choose normal

end
end OwfCommit.PrivateStopping
