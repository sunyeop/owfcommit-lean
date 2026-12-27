import OwfCommit.Strings.Cut

/-! Support invariants for the inner and outer loops. Completed sessions
remain intact when later sessions append their public transcripts. -/
namespace OwfCommit.StringCommitment

open ProverInitializationScript (Script)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2300

variable {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}

private theorem traffic_append {n : ℕ} {u v : Transcript}
    (hu : Traffic P A n u) (hv : Traffic P A n v) : Traffic P A n (u ++ v) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (hu z) (hv z)

/-- Every successful turn adds one bounded sender message and a receiver
reply, and leaves bounded control for the next turn. -/
theorem rounds_reach (a : Uniform A) (n : ℕ) (h : Transcript)
    (r : Bits (P.receiverCoins n)) (c : Message) (l : ℕ)
    (ρ : Memory A n) (y : Result A n) (hc : c.length ≤ A.cap n)
    (mem : y ∈ ((rounds P A n h r ([],c) l).run l ρ).support) :
    y.1.1.length = l ∧ Legal P A n y.1 := by
  have run : y ∈ ((rounds P A n h r ([],c) l).run (l * 1) ρ).support := by
    simpa only [Nat.mul_one] using mem
  clear mem
  unfold rounds at run
  induction l generalizing y with
  | zero =>
    rw [Script.loop_run_zero, PMF.mem_support_pure_iff] at run
    subst y
    exact ⟨rfl, by simp [Traffic], hc⟩
  | succ l ih =>
    rw [Script.loop_run_succ, PMF.mem_support_bind_iff] at run
    obtain ⟨z, hz, last⟩ := run
    obtain ⟨len, past, _⟩ := ih z hz
    have fit : (A.send n (h ++ z.1.1) z.1.2).word.env ≤ space P A n :=
      (a.env n _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    rw [turn, Script.map_run, PMF.mem_support_map_iff] at last
    obtain ⟨w, hw, rfl⟩ := last
    rw [issue, Script.call_run _ _ fit, PMF.mem_support_map_iff] at hw
    obtain ⟨p, _, rfl⟩ := hw
    have sizes := a.length n (h ++ z.1.1) z.1.2 p.1
    refine ⟨by simp [add, len], traffic_append past ?_, sizes.2⟩
    intro v hv
    rw [List.mem_singleton] at hv
    subst v
    exact ⟨sizes.1, r, z.1.1, rfl⟩

/-- Each completed session extends the previous transcript by exactly
the public round count, without changing its prefix. -/
theorem many_reach (a : Uniform A) (n : ℕ) (x : Row) (l : ℕ)
    (ρ : Memory A n) (y : Result A n) (hx : Legal P A n x)
    (mem : y ∈ ((many P A n x l).run (l * sessionSteps P n) ρ).support) :
    y.1.1.length = x.1.length + l * P.rounds n ∧ Legal P A n y.1 ∧
      ∃ s, y.1.1 = x.1 ++ s := by
  unfold many at mem
  induction l generalizing y with
  | zero =>
    rw [Script.loop_run_zero, PMF.mem_support_pure_iff] at mem
    subst y
    exact ⟨by simp, hx, [], (List.append_nil _).symm⟩
  | succ l ih =>
    rw [Script.loop_run_succ, PMF.mem_support_bind_iff] at mem
    obtain ⟨z, hz, last⟩ := mem
    obtain ⟨len, legal, s, pre⟩ := ih z hz
    rw [session, sessionSteps, Script.bind_run, PMF.mem_support_bind_iff] at last
    obtain ⟨p, _, hp⟩ := last
    rw [Script.map_run, PMF.mem_support_map_iff] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    obtain ⟨size, now, control⟩ :=
      rounds_reach a n z.1.1 p.1 z.1.2 (P.rounds n) p.2 w legal.2 hw
    refine ⟨?_, ⟨traffic_append legal.1 now, control⟩, s ++ w.1.1, ?_⟩
    · simp only [List.length_append, len, size, Nat.succ_mul, Nat.add_assoc]
    · simp only [pre, List.append_assoc]

/-- The transcript at the selected position is unchanged after the suffix. -/
theorem slot_eq (a : Uniform A) (n : ℕ) (q : Cut P A n (P.rounds n))
    (ρ : Memory A n) (y : Result A n)
    (mem : y ∈ ((rest P A n q.i.val q.x q.t).run
      ((m n - (q.i.val + 1)) * sessionSteps P n) ρ).support) :
    slot P n q.i.val y.1.1 = q.t := by
  have legal : Legal P A n (q.x.1 ++ q.t, q.x.2) :=
    ⟨traffic_append q.past.1 q.now, q.past.2⟩
  obtain ⟨_, _, s, pre⟩ :=
    many_reach a n _ (m n - (q.i.val + 1)) ρ y legal mem
  change y.1.1 = (q.x.1 ++ q.t) ++ s at pre
  rw [slot, pre, List.append_assoc, ← q.len, List.drop_left]
  simpa only [q.len_t] using (List.take_left (l₁ := q.t) (l₂ := s))

end OwfCommit.StringCommitment
