import OwfCommit.Trees.ProtocolGrid
import OwfCommit.Commitment.PublicStop

/-!
# Counting public exchanges across the commitment grid

Bound the number of tree nodes and the width of each node, then use the two phase clocks
to bound the total number of public rounds.
-/

namespace OwfCommit.ExchangeCost

open NativeHonestTree NativeTape.Reader NativeTreeProtocol ThresholdParameters
open HonestOpening TwoPhaseCommitment

private theorem length_flat_ofFn {α : Type} {a : ℕ} (f : Fin a → List α) :
    (List.ofFn f).flatten.length = ∑ i, (f i).length := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, Fin.sum_univ_succ, ih]

theorem phase_job_counts (s : Shape) :
    (firstSources s ++ firstParents s).length = s.ids.length ∧
      (secondOrder s).length = s.ids.length := by
  induction s with
  | source => simp [firstSources, firstParents, secondOrder, Shape.ids]
  | parent id p q a ch ih =>
    have first (i : Fin a) := (ih i).1
    have second (i : Fin a) := (ih i).2
    simp only [List.length_append] at first
    simp only [firstSources, firstParents, secondOrder, Shape.ids, List.length_append,
      List.length_cons, List.length_nil, zero_add, length_flat_ofFn]
    constructor
    · rw [← add_assoc, ← Finset.sum_add_distrib]
      simp only [first]
    · simp only [second]

theorem regular_jobs (widths : ℕ → NodeSpec × NodeSpec) (j start : ℕ) :
    (Shape.regular widths j start).ids.length = subtreeSize j := by
  induction j generalizing start with
  | zero => rfl
  | succ j ih =>
    simp [Shape.regular, Shape.ids, ih, subtreeSize, add_comm]
    omega

theorem tree_jobs {n N d : ℕ} (θ : Grid n N) (normal : output n 0 < n) (hN : 0 < N) :
    (tree d θ normal hN).ids.length = 1 + N * subtreeSize (depth n) := by
  simp only [ThresholdParameters.tree, Shape.thresholdTree, Shape.ids, List.length_cons, length_flat_ofFn,
    regular_jobs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Nat.add_comm (N * subtreeSize (depth n)) 1

/-- A completed triangular node uses two public exchanges per pivot. -/
theorem completed_node_length {m k position : ℕ} {y : Bits (k+m)} {wire : Transcript}
    {t : InteractiveHashing.PublicTranscript m k} (h : process m k position y wire = .complete t) :
    wire.length = 2*m := by
  rw [(complete_exchange position y wire t h).1, exchanges_length]

private theorem exchanges_width {m k : ℕ} (position : ℕ) (t : InteractiveHashing.PublicTranscript m k) :
    ∀ packet ∈ exchanges position t, packet.1.length ≤ 1 ∧ packet.2.length ≤ position+k+m := by
  induction m generalizing position with
  | zero => simp [exchanges]
  | succ m ih =>
    change (Bits (k+m) × Bool) × InteractiveHashing.PublicTranscript m k at t
    obtain ⟨⟨row, bit⟩, tail⟩ := t
    intro packet hp
    simp only [exchanges, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · simp [InteractiveHashing.encodeRow]; omega
    · simp
    · obtain ⟨s, r⟩ := ih (position+1) tail packet hp
      exact ⟨s, by omega⟩

/-- The packets in a completed node are blank prompts and one-bit answers,
with receiver rows occupying at most the full triangular label width. -/
theorem completed_node_packet_width {m k : ℕ} {y : Bits (k+m)} {wire : Transcript}
    {t : InteractiveHashing.PublicTranscript m k} (h : process m k 0 y wire = .complete t)
    (packet : Message × Message) (hp : packet ∈ wire) :
    packet.1.length ≤ 1 ∧ packet.2.length ≤ k+m := by
  rw [(complete_exchange 0 y wire t h).1] at hp
  simpa only [zero_add] using exchanges_width 0 t packet hp

private theorem subtreeSize_bound (j : ℕ) : subtreeSize j + 1 ≤ 2*7^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    calc
      _ = 1 + 7 * subtreeSize j + 1 := rfl
      _ ≤ 7 * (subtreeSize j + 1) := by omega
      _ ≤ 7 * (2*7^j) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

theorem depth_power_bound (n : ℕ) : 2^depth n ≤ 2*(n+1) := by
  by_cases big : 1 < n
  · have hp := Nat.clog_pos (b:=2) (by decide) big
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have lower := Nat.pow_pred_clog_lt_self (b:=2) (by decide) big
    rw [hj, Nat.pred_succ] at lower
    unfold depth
    rw [hj, pow_succ, mul_comm (2^j) 2]
    exact Nat.mul_le_mul_left 2 (by omega)
  · have small : n = 0 ∨ n = 1 := by omega
    rcases small with rfl | rfl <;> decide

def treeJobBound (n N : ℕ) : ℕ := 1 + 16*N*(n+1)^3

theorem tree_jobs_le {n N d : ℕ} (θ : Grid n N) (normal : output n 0 < n) (hN : 0 < N) :
    (tree d θ normal hN).ids.length ≤ treeJobBound n N := by
  have powBound : 7^depth n ≤ (2*(n+1))^3 := calc
    _ ≤ 8^depth n := Nat.pow_le_pow_left (by decide) _
    _ = (2^depth n)^3 := by rw [show (8 : ℕ) = 2^3 from rfl, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (depth_power_bound n) _
  have s : subtreeSize (depth n) ≤ 2 * (2*(n+1))^3 :=
    (Nat.le_add_right _ _).trans ((subtreeSize_bound _).trans (Nat.mul_le_mul_left _ powBound))
  rw [tree_jobs, treeJobBound]
  calc
    _ ≤ 1 + N * (2 * (2*(n+1))^3) := Nat.add_le_add_left (Nat.mul_le_mul_left _ s) _
    _ = _ := by ring

/-- A polynomial upper bound for the padded input width of any scheduled node. -/
def nodeWidthBound (n N d : ℕ) : ℕ := n + d + 7*n + N*n

def Fits (v : ℕ) : Shape → Prop
  | .source _ p q => p.inputWidth ≤ v ∧ q.inputWidth ≤ v
  | .parent _ p q _ ch => p.inputWidth ≤ v ∧ q.inputWidth ≤ v ∧ ∀ i, Fits v (ch i)

private theorem regular_fits (v : ℕ) (widths : ℕ → NodeSpec × NodeSpec)
    (h : ∀ j, (widths j).1.inputWidth ≤ v ∧ (widths j).2.inputWidth ≤ v) (j start : ℕ) :
    Fits v (Shape.regular widths j start) := by
  induction j generalizing start with
  | zero => exact h 0
  | succ j ih => exact ⟨(h (j+1)).1, (h (j+1)).2, fun _ => ih _⟩

theorem tree_fits {n N d : ℕ} (θ : Grid n N) (normal : output n 0 < n) (hN : 0 < N) :
    Fits (nodeWidthBound n N d) (tree d θ normal hN) := by
  have root : N * k n ≤ nodeWidthBound n N d := by
    have kn : k n ≤ n := by unfold output at normal; omega
    exact (Nat.mul_le_mul_left N kn).trans (by unfold nodeWidthBound; omega)
  refine ⟨root, root, fun i => regular_fits _ _ ?_ _ _⟩
  intro j
  cases j with
  | zero =>
    have leaf : max n d ≤ nodeWidthBound n N d := by
      rw [max_le_iff]; unfold nodeWidthBound; omega
    exact ⟨leaf, leaf⟩
  | succ j =>
    have lower : depth n - j ≤ depth n := Nat.sub_le ..
    have width : 7 * output n j ≤ nodeWidthBound n N d := by
      unfold output at normal ⊢
      unfold nodeWidthBound
      omega
    exact ⟨width, width⟩

theorem fits_jobs {v : ℕ} (s : Shape) (h : Fits v s) :
    (∀ j ∈ firstSources s, (j : ℕ × NodeSpec).2.inputWidth ≤ v) ∧
    (∀ j ∈ firstParents s, (j : ℕ × NodeSpec).2.inputWidth ≤ v) ∧
    (∀ j ∈ secondOrder s, (j : ℕ × NodeSpec).2.inputWidth ≤ v) := by
  induction s with
  | source id p q =>
    change p.inputWidth ≤ v ∧ q.inputWidth ≤ v at h
    simpa [firstSources, firstParents, secondOrder] using h
  | parent id p q a ch ih =>
    change p.inputWidth ≤ v ∧ q.inputWidth ≤ v ∧ ∀ i, Fits v (ch i) at h
    simp only [firstSources, firstParents, secondOrder, List.mem_append, List.mem_flatten,
      List.mem_ofFn, List.mem_singleton]
    refine ⟨?_, ?_, ?_⟩
    · rintro j ⟨_, ⟨i, rfl⟩, hj⟩
      exact (ih i (h.2.2 i)).1 j hj
    · rintro j (⟨_, ⟨i, rfl⟩, hj⟩ | rfl)
      · exact (ih i (h.2.2 i)).2.1 j hj
      · exact h.1
    · rintro j (⟨_, ⟨i, rfl⟩, hj⟩ | rfl)
      · exact (ih i (h.2.2 i)).2.2 j hj
      · exact h.2.1

private theorem clock_le (v : ℕ) (jobs : Jobs) (h : ∀ j ∈ jobs, j.2.inputWidth ≤ v) :
    clock jobs ≤ 14 * v * jobs.length := by
  induction jobs with
  | nil => simp [clock]
  | cons j js ih =>
    have step : j.2.rounds ≤ 14*v := by
      have width := h j (List.mem_cons_self ..)
      unfold NodeSpec.rounds NodeSpec.challenges
      omega
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change j.2.rounds + clock js ≤ 14 * v * (js.length + 1)
    rw [Nat.mul_succ, add_comm (14*v*js.length)]
    exact Nat.add_le_add step tail

def phaseRoundBound (n N d : ℕ) : ℕ := 14 * nodeWidthBound n N d * treeJobBound n N

theorem phase_clocks_le {n N d : ℕ} (θ : Grid n N) (normal : output n 0 < n) (hN : 0 < N) :
    ProtocolGrid.firstClock (tree d θ normal hN) ≤ phaseRoundBound n N d ∧
      ProtocolGrid.secondClock (tree d θ normal hN) ≤ phaseRoundBound n N d := by
  let s := tree d θ normal hN
  have fit := fits_jobs s (tree_fits θ normal hN)
  have counts := phase_job_counts s
  have bound : s.ids.length ≤ treeJobBound n N := tree_jobs_le θ normal hN
  have first := clock_le (nodeWidthBound n N d) (firstSources s ++ firstParents s) (by
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact fit.1 j hj
    · exact fit.2.1 j hj)
  have second := clock_le (nodeWidthBound n N d) (secondOrder s) fit.2.2
  exact ⟨first.trans (by rw [counts.1]; exact Nat.mul_le_mul_left _ bound),
    second.trans (by rw [counts.2]; exact Nat.mul_le_mul_left _ bound)⟩

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ}
  (K : ProtocolGrid.KeyWire F) (f : (n : ℕ) → Bits n → Bits (d n))

/-- Every scheduled threshold and repetition uses the same two public clocks. -/
theorem scheduled_clocks (n : ℕ) (h : output n 0 < n) :
    (ProtocolGrid.schedule K f).firstRounds n =
        ProtocolGrid.firstClock (ProtocolGrid.normalShape (d n) (ProtocolGrid.rootPred F n) h) ∧
      (ProtocolGrid.schedule K f).secondRounds n =
        ProtocolGrid.secondClock (ProtocolGrid.normalShape (d n) (ProtocolGrid.rootPred F n) h) :=
  ProtocolGrid.threshold_induction K f n h 0 0
    (fun _ {_ _ r₁ r₂ _ _} _ =>
      r₁ = ProtocolGrid.firstClock (ProtocolGrid.normalShape (d n) (ProtocolGrid.rootPred F n) h) ∧
      r₂ = ProtocolGrid.secondClock (ProtocolGrid.normalShape (d n) (ProtocolGrid.rootPred F n) h))
    (fun _ => ⟨rfl, rfl⟩)

theorem normal_rounds (n : ℕ) (h : output n 0 < n) :
    (ProtocolGrid.schedule K f).copies.protocol.rounds n =
      (ProtocolGrid.schedule K f).copies.count n *
        ((ProtocolGrid.schedule K f).firstRounds n + (ProtocolGrid.schedule K f).secondRounds n + 4) := by
  let A := ProtocolGrid.schedule K f
  have normal : A.normal n = true := (ProtocolGrid.normal_iff K f n).mpr h
  change (if A.normal n then A.copies.count n * (A.firstRounds n + 3 + A.secondRounds n + 1)
      else 1) = A.copies.count n * (A.firstRounds n + A.secondRounds n + 4)
  simp only [normal, ite_true, eq_self]
  congr 1
  omega

/-- Exchange bound for the wire schedule, including all shared copies and fallback. -/
theorem rounds_le (n : ℕ) :
    (ProtocolGrid.schedule K f).copies.protocol.rounds n ≤
      1 + (8*(n+1)^6*(F.width n+1)) * (2 * phaseRoundBound n (F.width n) (d n) + 4) := by
  by_cases h : output n 0 < n
  · have actual := scheduled_clocks K f n h
    have bounds := phase_clocks_le (ProtocolGrid.firstVariant (N := ProtocolGrid.rootPred F n + 1) h)
      (d := d n) h (Nat.zero_lt_succ _)
    change ProtocolGrid.firstClock (ProtocolGrid.normalShape (d n) (ProtocolGrid.rootPred F n) h) ≤ _ ∧
      ProtocolGrid.secondClock (ProtocolGrid.normalShape (d n) (ProtocolGrid.rootPred F n) h) ≤ _ at bounds
    rw [ProtocolGrid.rootWidth (F := F) h] at bounds
    have span : (ProtocolGrid.schedule K f).firstRounds n + (ProtocolGrid.schedule K f).secondRounds n + 4 ≤
        2 * phaseRoundBound n (F.width n) (d n) + 4 := by
      rw [actual.1, actual.2]
      have first := bounds.1
      have second := bounds.2
      omega
    rw [normal_rounds K f n h]
    exact (Nat.mul_le_mul (ProtocolGrid.copiesBound K f n) span).trans (by omega)
  · have fallback : (ProtocolGrid.schedule K f).normal n = false := by
      cases eq : (ProtocolGrid.schedule K f).normal n with
      | false => rfl
      | true => exact (h ((ProtocolGrid.normal_iff K f n).mp eq)).elim
    change (if (ProtocolGrid.schedule K f).normal n then _ else 1) ≤ _
    simp only [fallback, Bool.false_eq_true, ite_false]
    omega

/-- The public stop wrapper leaves the exchange clock unchanged. -/
theorem guarded_rounds_le (R : PublicStop.Rule) (n : ℕ) :
    (R.protocol (ProtocolGrid.schedule K f).copies.protocol).rounds n ≤
      1 + (8*(n+1)^6*(F.width n+1)) * (2 * phaseRoundBound n (F.width n) (d n) + 4) :=
  rounds_le K f n

end OwfCommit.ExchangeCost
