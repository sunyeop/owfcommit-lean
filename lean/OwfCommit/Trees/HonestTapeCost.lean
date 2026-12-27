import OwfCommit.Trees.ExchangeCost
import OwfCommit.Binding.GuessCircuitCost

/-!
# Randomness for the honest parties

Bound the lengths of the two tapes used by the stopped protocol, including the
repetitions across the grid of threshold choices.
-/

namespace OwfCommit.HonestTapeCost

open NativeHonestTree NativeTape NativeTape.Reader NativeTreeProtocol ThresholdParameters
open HonestOpening TwoPhaseCommitment ExchangeCost

private theorem vec_width {X : Type} (m : ℕ) (r : Fin m → Reader X) :
    (vec m r).width = ∑ i, (r i).width := by
  induction m with
  | zero => simp [vec, Reader.pure]
  | succ m ih => simp [vec, Reader.map, Reader.pair, ih, Fin.sum_univ_succ]

private theorem seed_le (v : ℕ) (p q : NodeSpec)
    (hp : p.inputWidth ≤ v) (hq : q.inputWidth ≤ v) :
    p.seedWidth + q.seedWidth ≤ 14*v := by
  unfold NodeSpec.seedWidth
  omega

private theorem tree_width_le {n : ℕ} (encode : Bits n → Message) (v : ℕ)
    (s : Shape) (fits : Fits v s) :
    (Reader.tree encode s).width ≤ (n+14*v)*s.ids.length := by
  induction s with
  | source id p q =>
    change n + (p.seedWidth + q.seedWidth) ≤ (n+14*v)*1
    rw [Nat.mul_one]
    exact Nat.add_le_add_left (seed_le v p q fits.1 fits.2) n
  | parent id p q ar ch ih =>
    have children : (vec ar (fun i => Reader.tree encode (ch i))).width ≤
        (n+14*v)*(∑ i, (ch i).ids.length) := by
      rw [vec_width, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ih i (fits.2.2 i)
    have ids : (Shape.parent id p q ar ch).ids.length =
        (∑ i, (ch i).ids.length) + 1 := by
      simp [Shape.ids, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    have changeWidth : (Reader.tree encode (.parent id p q ar ch)).width =
        (vec ar (fun i => Reader.tree encode (ch i))).width +
          (p.seedWidth + q.seedWidth) := rfl
    rw [changeWidth, ids, Nat.mul_succ]
    exact Nat.add_le_add children ((seed_le v p q fits.1 fits.2.1).trans (by omega))

private theorem rows_width_le (m k : ℕ) : (rowTape m k).width ≤ m*(k+m) := by
  induction m with
  | zero => simp [rowTape, Reader.pure]
  | succ m ih =>
    change (k+m) + (rowTape m k).width ≤ (m+1)*(k+(m+1))
    rw [Nat.succ_mul, Nat.add_comm (m*(k+(m+1)))]
    exact Nat.add_le_add (by omega) (ih.trans (Nat.mul_le_mul_left _ (by omega)))

private theorem table_width_le (v : ℕ) (jobs : Jobs)
    (fits : ∀ j ∈ jobs, j.2.inputWidth ≤ v) :
    (table jobs).width ≤ (7*v)*(7*v)*jobs.length := by
  induction jobs with
  | nil => simp [table, Reader.pure]
  | cons j jobs ih =>
    have hw := fits j (List.mem_cons_self ..)
    have hfit := j.2.outputFit
    have label : j.2.outputWidth + j.2.challenges ≤ 7*v := by
      unfold NodeSpec.challenges
      omega
    have rows : (rowTape j.2.challenges j.2.outputWidth).width ≤ (7*v)*(7*v) :=
      (rows_width_le _ _).trans (Nat.mul_le_mul (by omega) label)
    have rest := ih fun j h => fits j (List.mem_cons_of_mem _ h)
    change (rowTape j.2.challenges j.2.outputWidth).width + (table jobs).width ≤
      (7*v)*(7*v)*(jobs.length+1)
    rw [Nat.mul_succ, add_comm ((7*v)*(7*v)*jobs.length)]
    exact Nat.add_le_add rows rest

private theorem receiver_width_le (v : ℕ) (s : Shape) (fits : Fits v s) :
    (receiver s).width ≤ 2*((7*v)*(7*v)*s.ids.length) := by
  obtain ⟨src, par, snd⟩ := fits_jobs s fits
  have one := table_width_le v (firstSources s ++ firstParents s) (by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact src j h
    · exact par j h)
  have two := table_width_le v (secondOrder s) snd
  rw [(phase_job_counts s).1] at one
  rw [(phase_job_counts s).2] at two
  change (table (firstSources s ++ firstParents s)).width + (table (secondOrder s)).width ≤ _
  rw [two_mul]
  exact Nat.add_le_add one two

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ}
  (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

private theorem senderMax_le {n N d : ℕ} (h : output n 0 < n) :
    ProtocolGrid.senderMax d N h ≤
      (n+14*nodeWidthBound n (N+1) d)*treeJobBound n (N+1) + 2*(N+1) := by
  apply Finset.sup_le
  intro θ _
  let s := ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)
  have fits := tree_fits (d := d) θ h (Nat.zero_lt_succ _)
  have width := tree_width_le (pad (m := n) (inputWidth n d)) _ s fits
  have count := tree_jobs_le (d := d) θ h (Nat.zero_lt_succ _)
  have bound := width.trans (Nat.mul_le_mul_left _ count)
  change (Reader.tree (pad (m := n) (inputWidth n d)) s).width + ((N+1)+(N+1)) ≤ _
  rw [two_mul]
  exact Nat.add_le_add_right bound _

private theorem scheduled_trees (n : ℕ) :
    (ProtocolGrid.schedule K f).treeSender n ≤
      (n+14*nodeWidthBound n (F.width n) (d n))*treeJobBound n (F.width n) + 2*F.width n ∧
    (ProtocolGrid.schedule K f).treeReceiver n ≤
      2*((7*nodeWidthBound n (F.width n) (d n))^2*treeJobBound n (F.width n)) := by
  by_cases h : output n 0 < n
  · constructor
    · rw [ProtocolGrid.senderMax_eq K f n h, ProtocolGrid.inputPred_eq K f n]
      simpa only [ProtocolGrid.rootWidth (F := F) h] using
        (senderMax_le (N := ProtocolGrid.rootPred F n) (d := d n) h)
    · rw [ProtocolGrid.receiverWidth_eq K f n h, ProtocolGrid.inputPred_eq K f n]
      let θ := ProtocolGrid.firstVariant (N := ProtocolGrid.rootPred F n+1) h
      have fits := tree_fits (d := d n) θ h (Nat.zero_lt_succ _)
      have width := receiver_width_le _ _ fits
      have count := tree_jobs_le (d := d n) θ h (Nat.zero_lt_succ _)
      have bound := width.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ count))
      change (receiver (ProtocolGrid.normalShape (d n) (ProtocolGrid.rootPred F n) h)).width ≤
        2*((7*nodeWidthBound n (ProtocolGrid.rootPred F n+1) (d n)) *
          (7*nodeWidthBound n (ProtocolGrid.rootPred F n+1) (d n)) *
          treeJobBound n (ProtocolGrid.rootPred F n+1)) at bound
      simpa only [ProtocolGrid.rootWidth (F := F) h, pow_two] using bound
  · rw [(ProtocolGrid.fallback_tape_widths K f n h).1, (ProtocolGrid.fallback_tape_widths K f n h).2]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Includes all share masks and independent copy tapes, including the
declared tapes at fallback lengths. The stop wrapper preserves their sizes. -/
theorem tape_bits_le (R : PublicStop.Rule) (n : ℕ) :
    let A := ProtocolGrid.schedule K f
    let P := R.protocol A.copies.protocol
    let N := F.width n
    let v := nodeWidthBound n N (d n)
    let J := treeJobBound n N
    let C := 8*(n+1)^6*(N+1)
    P.senderCoins n ≤ C*(4*(N+1) + (n+14*v)*J) ∧
      P.receiverCoins n ≤ C*(K.width n+1+2*((7*v)^2*J)) := by
  dsimp only
  let A := ProtocolGrid.schedule K f
  let N := F.width n
  let v := nodeWidthBound n N (d n)
  let J := treeJobBound n N
  let C := 8*(n+1)^6*(N+1)
  have copies : A.copies.count n ≤ C := ProtocolGrid.copiesBound K f n
  have parts : A.componentsPred n ≤ A.copies.count n := by
    have increased := Nat.mul_le_mul_left (A.componentsPred n+1)
      (show 1 ≤ A.repetitionsPred n+1 by omega)
    simpa [Schedule.copies] using (Nat.le_succ (A.componentsPred n)).trans
      (by simpa only [Nat.mul_one] using increased)
  have input : A.inputPred n ≤ N := by
    rw [ProtocolGrid.inputPred_eq K f n]
    exact Nat.sub_le ..
  obtain ⟨s, r⟩ := scheduled_trees K f n
  have sender : 1 + (A.setup n).senderCoins (A.treeSender n) ≤ 4*(N+1)+(n+14*v)*J := by
    unfold CopySetup.senderCoins
    rw [ProtocolGrid.seedWidth K f n]
    change A.treeSender n ≤ (n+14*v)*J+2*N at s
    change 1 + (A.inputPred n + 1 + (A.inputPred n + 2 + A.treeSender n)) ≤ _
    omega
  have receiver : (A.setup n).receiverCoins (A.treeReceiver n) ≤ K.width n+1+2*((7*v)^2*J) := by
    unfold CopySetup.receiverCoins
    rw [ProtocolGrid.keyWidth K f n]
    change A.treeReceiver n ≤ 2*((7*v)^2*J) at r
    omega
  change A.componentsPred n + A.copies.count n * (A.setup n).senderCoins (A.treeSender n) ≤
      C*(4*(N+1)+(n+14*v)*J) ∧
    A.copies.count n * (A.setup n).receiverCoins (A.treeReceiver n) ≤ _
  refine ⟨?_, Nat.mul_le_mul copies receiver⟩
  calc
    _ ≤ A.copies.count n + A.copies.count n * (A.setup n).senderCoins (A.treeSender n) :=
      Nat.add_le_add_right parts _
    _ = A.copies.count n * (1 + (A.setup n).senderCoins (A.treeSender n)) := by ring
    _ ≤ C*(4*(N+1)+(n+14*v)*J) := Nat.mul_le_mul copies sender

private abbrev Poly (g : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n, g n ≤ c*(n+1)^k

private theorem Poly.mono {f g : ℕ → ℕ} (hg : Poly g) (h : ∀ n, f n ≤ g n) : Poly f := by
  obtain ⟨c,k,hg⟩ := hg
  exact ⟨c,k,fun n => (h n).trans (hg n)⟩

private theorem Poly.add {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f n + g n) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a+b,max i j,fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.le_add_left ..) (le_max_left ..))))
    ((hb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.le_add_left ..) (le_max_right ..))))

private theorem Poly.mul {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f n * g n) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a*b,i+j,fun n => (Nat.mul_le_mul (ha n) (hb n)).trans_eq ?_⟩
  rw [pow_add]
  ac_rfl

private theorem Poly.pow {f : ℕ → ℕ} (hf : Poly f) (p : ℕ) : Poly (fun n => f n^p) := by
  obtain ⟨c,k,h⟩ := hf
  refine ⟨c^p,k*p,fun n => (Nat.pow_le_pow_left (h n) p).trans_eq ?_⟩
  rw [mul_pow, pow_mul]

private theorem Poly.constant (c : ℕ) : Poly (fun _ => c) := ⟨c,0,by simp⟩

/-- The actual stopped grid supplies the simulator's polynomial public loop
length premise from bounds on the base TCR input and the OWF image width. -/
theorem protocolPolynomial (R : PublicStop.Rule)
    (hash : ∃ c k : ℕ, ∀ n, F.input n ≤ c*(n+1)^k)
    (image : ∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) :
    GuessCircuitCost.ProtocolPolynomial (R.protocol (ProtocolGrid.schedule K f).copies.protocol) := by
  have base : Poly (fun n => n+1) := ⟨1,1,by simp⟩
  have parameter : Poly (fun n => n) := base.mono Nat.le_succ
  have root : Poly F.width := (parameter.mul hash).mono fun n =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses n))
  have v : Poly (fun n => nodeWidthBound n (F.width n) (d n)) :=
    ((parameter.add image).add ((Poly.constant 7).mul parameter)).add (root.mul parameter)
  have J : Poly (fun n => treeJobBound n (F.width n)) :=
    (Poly.constant 1).add (((Poly.constant 16).mul root).mul (base.pow 3))
  have C : Poly (fun n => 8*(n+1)^6*(F.width n+1)) :=
    ((Poly.constant 8).mul (base.pow 6)).mul (root.add (Poly.constant 1))
  have tape := C.mul (((Poly.constant 4).mul (root.add (Poly.constant 1))).add
    ((parameter.add ((Poly.constant 14).mul v)).mul J))
  have phase := ((Poly.constant 14).mul v).mul J
  have rounds := (Poly.constant 1).add (C.mul (((Poly.constant 2).mul phase).add (Poly.constant 4)))
  exact (tape.add rounds).mono fun n => Nat.add_le_add (tape_bits_le K f R n).1 (guarded_rounds_le K f R n)

end OwfCommit.HonestTapeCost
