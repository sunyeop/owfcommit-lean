import V19SenderStages
import V19SenderCollision

/-! A finite prefix recorder followed by the sender's actual stopped continuation. -/
namespace OwfCommit.V19RecordedRun

open V19PublicKey V19KeyInjection V19SenderPreKey NativeSenderOpening PrefixExecution
open scoped Classical
noncomputable section

abbrev Slots (F : NativeTargetHash.Family) (n W : ℕ) := Fin W → Option (Bits (F.width n))

/-- The recorder sees only the public prefix and private sender state. Its outcomes
may keep a new private state, but cannot change the transcript or revive abort. -/
structure Recorder (F : NativeTargetHash.Family) (C : Circuit) (n W : ℕ) where
  write : Transcript → Private C → PMF (Slots F n W × Private C)
  finite : ∀ t s, (write t s).support.Finite

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

def record {C : Circuit} {n W : ℕ} (rec : Recorder F C n W) :
    V19SenderStages.View C → PMF (Slots F n W × V19SenderStages.View C)
  | none => PMF.pure (fun _ => none, none)
  | some (t,s) => (rec.write t s).map fun out => (out.1,some (t,out.2))

variable (I : Index F) (f : FunctionFamily d) (C : Circuit) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := V19Grid.schedule I.wire f
private abbrev P := R.protocol (S I f).copies.protocol
private abbrev proc := process C (P I f R) n (R.valid n)
private abbrev End := Option (V19SenderCollision.Terminal (S I f) R C n)
variable (i : Fin ((S I f).copies.count n))

private abbrev cut := V19PreKeyExecution.boundary (S I f) n i

abbrev cutView (tape : Tape (S I f) n) : PMF (V19SenderStages.View C) :=
  ((onTape C (P I f R) n (R.valid n) tape).run (cut I f n i)).map (observe C (P I f R) n)

private def restore (tape : Tape (S I f) n) : V19SenderStages.View C → End I f C R n
  | none => none
  | some (t,c,s) => some ⟨tape,t,c,s⟩

private def continueFrom (offset : ℕ) (p : End I f C R n) : ℕ → PMF (End I f C R n)
  | 0 => PMF.pure p
  | j+1 => (continueFrom offset p j).bind ((proc I f C R n).advance (offset+j))

def suffix (tape : Tape (S I f) n) (saved : V19SenderStages.View C) : PMF (End I f C R n) :=
  continueFrom I f C R n (cut I f n i) (restore I f C R n tape saved)
    ((P I f R).rounds n - cut I f n i)

def joint {W : ℕ} (rec : Recorder F C n W) : PMF (Slots F n W × Tape (S I f) n × End I f C R n) :=
  (PMF.uniformOfFintype (Tape (S I f) n)).bind fun tape =>
    (cutView I f C R n i tape).bind fun v =>
      (record rec v).bind fun saved =>
        (suffix I f C R n i tape saved.2).map fun terminal => (saved.1,tape,terminal)

private theorem pure_finite {X : Type} (x : X) : (PMF.pure x).support.Finite := by
  rw [PMF.support_pure]
  exact Set.finite_singleton _

private theorem map_finite {X Y : Type} {p : PMF X} (h : p.support.Finite) (g : X → Y) :
    (p.map g).support.Finite := by
  rw [PMF.support_map]
  exact h.image g

private theorem bind_finite {X Y : Type} {p : PMF X} {g : X → PMF Y}
    (h : p.support.Finite) (hg : ∀ x ∈ p.support, (g x).support.Finite) :
    (p.bind g).support.Finite := by
  rw [PMF.support_bind]
  exact h.biUnion hg

private theorem advance_finite (j : ℕ) (p : End I f C R n) :
    ((proc I f C R n).advance j p).support.Finite := by
  cases p with
  | none => exact pure_finite none
  | some p =>
    rw [Process.advance, step_outcomes]
    exact map_finite (Set.toFinite _) _

private theorem continue_finite (offset : ℕ) (p : End I f C R n) (k : ℕ) :
    (continueFrom I f C R n offset p k).support.Finite := by
  induction k with
  | zero => exact pure_finite p
  | succ k ih => exact bind_finite ih fun t _ => advance_finite I f C R n (offset+k) t

private theorem onTape_finite (tape : Tape (S I f) n) (k : ℕ) :
    ((onTape C (P I f R) n (R.valid n) tape).run k).support.Finite := by
  induction k with
  | zero => exact map_finite (pure_finite _) _
  | succ k ih => exact bind_finite ih fun t _ => advance_finite I f C R n k t

private theorem record_finite {W : ℕ} (rec : Recorder F C n W) (v : V19SenderStages.View C) :
    (record rec v).support.Finite := by
  rcases v with _ | ⟨t,s⟩
  · exact pure_finite _
  · exact map_finite (rec.finite t s) _

theorem joint_finite {W : ℕ} (rec : Recorder F C n W) : (joint I f C R n i rec).support.Finite := by
  apply bind_finite (Set.toFinite _)
  intro tape _
  apply bind_finite (map_finite (onTape_finite I f C R n tape (cut I f n i)) _)
  intro v _
  apply bind_finite (record_finite C n rec v)
  intro saved _
  exact map_finite (continue_finite I f C R n _ _ _) _

/-- Enumerate the support of the common recorded experiment. Both opening
tests use these same histories and their original probabilities. -/
def jointIndex {W : ℕ} (rec : Recorder F C n W) : letI := (joint_finite I f C R n i rec).fintype
    Fin (Fintype.card (joint I f C R n i rec).support) ≃ (joint I f C R n i rec).support :=
  letI := (joint_finite I f C R n i rec).fintype
  (Fintype.equivFin _).symm

private theorem run_continue (tape : Tape (S I f) n) (offset k : ℕ) :
    (onTape C (P I f R) n (R.valid n) tape).run (offset+k) =
      ((onTape C (P I f R) n (R.valid n) tape).run offset).bind
        (fun p => continueFrom I f C R n offset p k) := by
  induction k with
  | zero => simp [continueFrom]
  | succ k ih =>
    rw [Nat.add_succ, Process.run, ih, PMF.bind_bind]
    rfl

private theorem onTape_tape (tape : Tape (S I f) n) (k : ℕ) {p : End I f C R n}
    (hp : p ∈ ((onTape C (P I f R) n (R.valid n) tape).run k).support) :
    ∀ q, p = some q → q.tape = tape := by
  induction k generalizing p with
  | zero =>
    intro q eq
    subst p
    have eq : q = start C (P I f R) n tape := by
      simpa [Process.run,onTape,PMF.pure_map,PMF.mem_support_pure_iff] using hp
    rw [eq]
    rfl
  | succ k ih =>
    rw [Process.run, PMF.mem_support_bind_iff] at hp
    obtain ⟨p,prior,hp⟩ := hp
    intro q eq
    subst_vars
    cases p with
    | none => simp [Process.advance] at hp
    | some p =>
      obtain ⟨res,_,out⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      rcases res with _ | ⟨m,c,s⟩
      · cases out
      · by_cases live : R.valid n (exchange C (P I f R) n p m) = true
        · have same := Option.some.inj (by simpa only [reply,live,ite_true] using out :
            some (⟨p.tape,exchange C (P I f R) n p m,c,s⟩ : _ ) = some q)
          subst q
          exact ih prior p rfl
        · simp [reply,live] at out

private theorem cut_le_rounds (normal : (S I f).normal n = true) :
    cut I f n i ≤ (P I f R).rounds n := by
  change cut I f n i ≤ if (S I f).copies.normal n then
    (S I f).copies.count n * (S I f).copies.span n else 1
  rw [ite_eq_left (show (S I f).copies.normal n = true from normal)]
  have fit : (S I f).firstRounds n ≤ (S I f).copies.span n := by
    change (S I f).firstRounds n ≤ (S I f).firstRounds n + 3 + (S I f).secondRounds n + 1
    omega
  unfold cut V19PreKeyExecution.boundary
  exact (Nat.add_le_add_left fit _).trans (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt)

private theorem continue_answered (tape : Tape (S I f) n) (offset k : ℕ) (p : End I f C R n)
    (prior : ∀ q, p = some q → q.tape = tape ∧ V19SenderKey.Answered (P I f R) n tape q.transcript)
    {q : V19SenderCollision.Terminal (S I f) R C n}
    (hq : some q ∈ (continueFrom I f C R n offset p k).support) :
    q.tape = tape ∧ V19SenderKey.Answered (P I f R) n tape q.transcript := by
  induction k generalizing q with
  | zero =>
    have eq : some q = p := (PMF.mem_support_pure_iff _ _).mp hq
    exact prior q eq.symm
  | succ k ih =>
    rw [continueFrom, PMF.mem_support_bind_iff] at hq
    obtain ⟨r,hr,step⟩ := hq
    cases r with
    | none => simp [Process.advance] at step
    | some r =>
      obtain ⟨same,answered⟩ := ih hr
      have honest : V19SenderKey.Answered (P I f R) n r.tape r.transcript := same.symm ▸ answered
      obtain ⟨keep,replies⟩ := V19SenderKey.answered_advance C (P I f R) n (R.valid n) _ honest step
      exact ⟨keep.trans same, (keep.trans same) ▸ replies⟩

/-- A live recorded terminal has exactly the sampled tape and genuine receiver
replies, even when recording changes the private sender state. -/
theorem joint_answered {W : ℕ} (rec : Recorder F C n W) {saved : Slots F n W} {tape : Tape (S I f) n}
    {p : V19SenderCollision.Terminal (S I f) R C n}
    (hp : (saved,tape,some p) ∈ (joint I f C R n i rec).support) :
    p.tape = tape ∧ V19SenderKey.Answered (P I f R) n tape p.transcript := by
  unfold joint at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨r,hrTape,hp⟩ := hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨v,hv,hp⟩ := hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨l,s⟩,hs,hp⟩ := hp
  obtain ⟨q,hq,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  have eq' : l = saved ∧ r = tape ∧ q = some p := by simpa only [Prod.mk.injEq] using eq
  obtain ⟨hl,hr,hq'⟩ := eq'
  subst saved
  subst r
  subst q
  apply continue_answered I f C R n tape _ _ _ _ hq
  intro prior heq
  rcases v with _ | ⟨t,m⟩
  · have ss : (l,s) = (fun _ => none,none) := (PMF.mem_support_pure_iff _ _).mp hs
    rw [congrArg Prod.snd ss] at heq
    cases heq
  · obtain ⟨out,_,written⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    have view : s = some (t,out.2) := (congrArg Prod.snd written).symm
    rw [view] at heq
    have priorEq := Option.some.inj heq
    subst prior
    obtain ⟨previous,hprevious,viewEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    cases previous with
    | none => cases viewEq
    | some previous =>
      have fromRun : some previous ∈ ((proc I f C R n).run (cut I f n i)).support := by
        rw [run_mixture]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨tape,hrTape,hprevious⟩
      have reached := (reached_iff_support C (P I f R) n (R.valid n) _ previous).mpr fromRun
      have answered := V19SenderKey.receiver_reply C (P I f R) n (R.valid n) reached
      have tapeEq := onTape_tape I f C R n tape (cut I f n i) hprevious previous rfl
      have ht : previous.transcript = t := congrArg Prod.fst (Option.some.inj viewEq)
      change _ ∧ V19SenderKey.Answered (P I f R) n tape t
      rw [← ht, ← tapeEq]
      exact ⟨rfl,answered⟩

/-- A recorder with unchanged private marginal retains the original stopped
sender experiment when its list and receiver tape are forgotten. -/
theorem terminal_marginal {W : ℕ} (rec : Recorder F C n W)
    (normal : (S I f).normal n = true)
    (retained : ∀ t s, (rec.write t s).map Prod.snd = PMF.pure s) :
    (joint I f C R n i rec).map (fun row => row.2.2) = run C (P I f R) n (R.valid n) := by
  have preserve (v : V19SenderStages.View C) : (record rec v).map Prod.snd = PMF.pure v := by
    rcases v with _ | ⟨t,s⟩
    · simp [record,PMF.pure_map]
    · simp only [record,PMF.map_comp]
      change (rec.write t s).map ((fun z => some (t,z)) ∘ Prod.snd) = _
      rw [← PMF.map_comp, retained, PMF.pure_map]
  unfold joint
  unfold run
  rw [run_mixture]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
    show ∀ μ : PMF (End I f C R n), μ.map (fun p => p) = μ from PMF.map_id]
  congr 1
  funext tape
  let pre := (onTape C (P I f R) n (R.valid n) tape).run (cut I f n i)
  have restore_pre : pre.map (fun p => restore I f C R n tape (observe C (P I f R) n p)) = pre := by
    refine Eq.trans ?_ (PMF.bindOnSupport_pure pre)
    rw [← PMF.bind_pure_comp, ← PMF.bindOnSupport_eq_bind]
    congr 1
    funext p hp
    cases p with
    | none => rfl
    | some p =>
      have ht := onTape_tape I f C R n tape (cut I f n i) hp p rfl
      cases p
      cases ht
      rfl
  have keep (v : V19SenderStages.View C) :
      (record rec v).bind (fun s => suffix I f C R n i tape s.2) = suffix I f C R n i tape v := by
    change (record rec v).bind (suffix I f C R n i tape ∘ Prod.snd) = _
    rw [← PMF.bind_map (f := Prod.snd), preserve, PMF.pure_bind]
  simp only [keep]
  change (pre.map (observe C (P I f R) n)).bind (suffix I f C R n i tape) = _
  have full := run_continue I f C R n tape (cut I f n i) ((P I f R).rounds n - cut I f n i)
  rw [Nat.add_sub_of_le (cut_le_rounds I f R n i normal)] at full
  rw [full]
  change _ = pre.bind (fun p => continueFrom I f C R n (cut I f n i) p _)
  conv_rhs => rw [← restore_pre, PMF.bind_map]
  rw [PMF.bind_map]
  rfl

end
end OwfCommit.V19RecordedRun
