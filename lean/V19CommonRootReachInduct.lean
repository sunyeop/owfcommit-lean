import V19CommonRootReachSource

namespace OwfCommit.V19CommonRootReachInduct

open ClassicalInteraction NativeSenderOpening ProverInstruments PrefixExecution RecorderInstrument
open V19PrivateStopping V19KeyInjection V19PublicKey TwoPhaseCommitment V19RecorderInstrument
open scoped Classical
noncomputable section

/-- Sum the allowance of each completed public exchange. -/
def usedBefore (cost : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => usedBefore cost j + cost j

section Prefix

variable {C : Circuit} (D : Recording C) (good : ℕ → State C.memory → Prop)

/-- The support of the actual pre-send capture and the original sender
can be followed separately. -/
theorem emitBefore_preserves
    (capture : ∀ j (p : Row D) u, good u p.state →
      ∀ msg mem σ, some (msg,mem,σ) ∈ ((D.capture j p.transcript p.control p.memory).run p.state).support →
        good u σ)
    (send : ∀ j t c u (ρ : State C.memory), good u ρ →
      ∀ msg ctrl σ, some (msg,ctrl,σ) ∈ ((C.send j t c).run ρ).support → good u σ)
    (j : ℕ) (p : Row D) (u : ℕ) (ready : good u p.state) {e : Emission D}
    (seen : some e ∈ (emitBefore D j p).support) : good u e.state := by
  obtain ⟨pre,hpre,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases pre with _ | ⟨msg,mem,ρ⟩
  · simp [PMF.support_pure] at after
  · obtain ⟨out,hout,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp after
    rcases out with _ | ⟨packet,ctrl,σ⟩
    · cases eq
    · cases Option.some.inj eq
      exact send j p.transcript p.control u ρ (capture j p u ready msg mem ρ hpre) packet ctrl σ hout

variable (cost : ℕ → ℕ) (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule)

/-- Run a prefix induction with only the exchanges strictly below its
selected cut in scope. -/
theorem bounded_pruned_preserves
    (limit : ℕ) (start : good 0 C.initial)
    (step : ∀ j, j < limit → ∀ (p : Row D), good j p.state →
      ∀ e : Emission D, some e ∈ (emit D j p).support → good (j+1) e.state)
    (choose : Predicate D A n) (active : Active A n) (tape : Tape A n)
    (j : ℕ) (inside : j ≤ limit) {p : Row D}
    (seen : some p ∈ ((pruned D A n R choose tape active).run j).support) :
    good j p.state := by
  induction j generalizing p with
  | zero =>
    have eq : p = first D := by simpa [pruned,Process.run,PMF.pure_map,PMF.support_pure] using seen
    subst p
    exact start
  | succ j ih =>
    rw [Process.run] at seen
    obtain ⟨prior,hprior,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    rcases prior with _ | prior
    · simp [Process.advance,PMF.support_pure] at after
    · obtain ⟨out,hout,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp after
      rcases out with _ | e
      · cases eq
      · change keep D (next D A n R choose tape j prior (some e) active) = some p at eq
        let reply := wire A n R tape prior.transcript e.digest
        let t := prior.transcript ++ [(e.digest,reply)]
        by_cases valid : R.valid n t = true
        · have read : answer D n R prior.transcript e reply = some ⟨t,e.control,e.state,e.memory⟩ :=
            ite_eq_left valid
          simp only [next,show wire A n R tape prior.transcript e.digest = reply from rfl,
            read,Option.map_some,keep] at eq
          split at eq
          · have same := congrArg (fun row : Row D => row.state) (Option.some.inj eq)
            rw [← same]
            exact step j (by omega) prior (ih (by omega) hprior) e hout
          · cases eq
        · have read : answer D n R prior.transcript e reply = none := ite_eq_right valid
          simp [next,show wire A n R tape prior.transcript e.digest = reply from rfl,read,keep] at eq
/-- The original pruned prefix preserves the invariant at its actual
supported rows, with one allowance charged per completed exchange. -/
theorem pruned_preserves
    (start : good 0 C.initial)
    (step : ∀ j (p : Row D) u, good u p.state →
      ∀ e : Emission D, some e ∈ (emit D j p).support → good (u+cost j) e.state)
    (choose : Predicate D A n) (active : Active A n) (tape : Tape A n)
    (j : ℕ) {p : Row D} (seen : some p ∈ ((pruned D A n R choose tape active).run j).support) :
    good (usedBefore cost j) p.state := by
  exact bounded_pruned_preserves D (fun k ρ => good (usedBefore cost k) ρ) A n R j start
    (fun k _ p ready e live => step k p (usedBefore cost k) ready e live)
    choose active tape j le_rfl seen

end Prefix

section Native

open private OwfCommit.V19OrderedRecorder.postAction from V19OrderedRecorder
open private OwfCommit.V19RootCoverage.D OwfCommit.V19RootCoverage.pending
  OwfCommit.V19RootCoverage.cut OwfCommit.V19RootCoverage.choose from V19RootCoverage

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true)

private abbrev Grid := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((Grid I f).copies.count n)

variable {W T sites padded estimates seeds indices fingerprints : ℕ} {Image Ω E : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W] [Fintype Ω] [Fintype E]

private abbrev Log := V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (initial : Copy I f n → Log (T := T) (sites := sites) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))
  (root : Copy I f n → Transcript → Message → C.Control →
    Log (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Fin ((Grid I f).componentsPred n+1))

local notation "G" => (Grid I f)
local notation "active" => (componentActive (Grid I f) n component)
local notation "D₀" => (OwfCommit.V19RootCoverage.D I f C n normal ops initial root component (W := W))

/-- The unused-window accounting spends slots only on prior enabled root
recordings that take place at the outgoing digest. -/
def rootCost (W j : ℕ) : ℕ := if (scheduled G n (j+1)).any active then W-1 else 0

variable (good : ℕ → State C.memory → Prop)

private theorem post_preserves
    (weaken : ∀ u v (ρ : State C.memory), u ≤ v → good u ρ → good v ρ)
    (rootStep : ∀ i t mask ctrl source u (ρ : State C.memory), good u ρ →
      ∀ (z : StoppedOutcome Ω E (Bits (F.width n)) W) σ,
        (z,σ) ∈ (measured ((root i t mask ctrl source).liveStopped W) ρ).support →
        good (u+z.2.1.val) σ)
    (j : ℕ) (p : Row D₀) (e : Emission D₀) (u : ℕ) (ready : good u e.state)
    {msg : Message} {mem : (D₀).Memory} {σ : State C.memory}
    (seen : some (msg,mem,σ) ∈ ((OwfCommit.V19OrderedRecorder.postAction (F := F) (W := W)
      G n active root some j p.transcript e.digest e.control e.memory).run e.state).support) :
    good (u+rootCost I f n component W j) σ := by
  by_cases idle : (scheduled G n (j+1)).any active = false
  · rw [V19OrderedRecorder.post_idle G n active root some j idle p.transcript e.digest e.control e.memory e.state] at seen
    have h : some (msg,mem,σ) = some ([],e.memory,e.state) :=
      (PMF.mem_support_pure_iff _ _).mp seen
    have hs : σ = e.state := congrArg (fun x => x.2.2) (Option.some.inj h)
    simpa [rootCost,idle,hs] using ready
  · cases hit : scheduled G n (j+1) with
    | none => simp [hit] at idle
    | some i =>
      have on : active i = true := by simpa [hit] using idle
      simp only [OwfCommit.V19OrderedRecorder.postAction,hit,ite_eq_left on,V19ScheduledRecorder.captureAction_run] at seen
      obtain ⟨⟨z,ρ⟩,hz,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
      have hs : ρ = σ := congrArg (fun x => x.2.2) (Option.some.inj eq)
      rw [← hs]
      apply weaken _ _ _ _ (rootStep i p.transcript e.digest e.control (e.memory.sources i) u e.state ready z ρ hz)
      simp only [rootCost,hit,Option.any_some,on,ite_true]
      have := z.2.1.isLt
      omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1800 in
/-- The actual public pre-root law, including the mask's own posterior.
The remaining hypotheses are local to individual capture, send and root
instruments. The scheduled prior roots contribute only their allowance. -/
theorem preRoot_preserves
    (start : good 0 C.initial)
    (weaken : ∀ u v (ρ : State C.memory), u ≤ v → good u ρ → good v ρ)
    (capture : ∀ j (p : Row D₀) u, good u p.state →
      ∀ msg mem σ, some (msg,mem,σ) ∈ (((D₀).capture j p.transcript p.control p.memory).run p.state).support →
        good u σ)
    (send : ∀ j t c u (ρ : State C.memory), good u ρ →
      ∀ msg ctrl σ, some (msg,ctrl,σ) ∈ ((C.send j t c).run ρ).support → good u σ)
    (rootStep : ∀ i t mask ctrl source u (ρ : State C.memory), good u ρ →
      ∀ (z : StoppedOutcome Ω E (Bits (F.width n)) W) σ,
        (z,σ) ∈ (measured ((root i t mask ctrl source).liveStopped W) ρ).support →
        good (u+z.2.1.val) σ)
    (i : Copy I f n) {m}
    (seen : some m ∈ (V19RootCoverage.preRootLaw I f C n normal ops initial root component i (W := W)).support) :
    good (usedBefore (rootCost I f n component W) (OwfCommit.V19RootCoverage.cut I f n i)) m.state := by
  let cost := rootCost I f n component W
  have step : ∀ j (p : Row D₀) u, good u p.state →
      ∀ e : Emission D₀, some e ∈ (emit D₀ j p).support → good (u+cost j) e.state := by
    intro j p u ready e live
    change some e ∈ ((emitBefore D₀ j p).bind
      (afterEmission D₀ j p (OwfCommit.V19OrderedRecorder.postAction (F := F) (W := W)
        G n active root some))).support at live
    obtain ⟨pre,hpre,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
    rcases pre with _ | pre
    · simp [afterEmission,PMF.support_pure] at after
    · obtain ⟨out,hout,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp after
      rcases out with _ | ⟨msg,mem,σ⟩
      · cases eq
      · cases Option.some.inj eq
        exact post_preserves I f C n normal ops initial root component good weaken rootStep j p pre u
          (emitBefore_preserves D₀ good capture send j p u ready hpre) hout
  unfold V19RootCoverage.preRootLaw at seen
  obtain ⟨past,_,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨p,hp,sent⟩ := (PMF.mem_support_bind_iff _ _ _).mp after
  rcases p with _ | p
  · simp [V19RootCoverage.sendAtMask,PMF.support_pure] at sent
  · have prior := pruned_preserves D₀ good cost G n (V19Abort.rule I.wire f) start step
      (OwfCommit.V19RootCoverage.choose I f C n normal ops initial root component (W := W)) active
      _ (OwfCommit.V19RootCoverage.cut I f n i) hp
    change some m ∈ (V19PostMaskCut.sendMask (OwfCommit.V19RootCoverage.cut I f n i)
      p.transcript (p.control,p.state) p.memory).support at sent
    unfold V19PostMaskCut.sendMask at sent
    obtain ⟨out,hout,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp sent
    rcases out with _ | ⟨msg,ctrl,σ⟩
    · cases eq
    · cases Option.some.inj eq
      exact send _ p.transcript p.control _ p.state prior msg ctrl σ hout

/-- Enabled root copies whose post-send capture is already complete. -/
def completedRoots (j : ℕ) : Finset (Copy I f n) :=
  Finset.univ.filter fun i => active i = true ∧ OwfCommit.V19RootCoverage.cut I f n i < j

private theorem scheduled_cut (i : Copy I f n) (j : ℕ) :
    scheduled G n (j+1) = some i ↔ OwfCommit.V19RootCoverage.cut I f n i = j := by
  constructor
  · intro h
    have hc := scheduled_some G n h
    change OwfCommit.V19RootCoverage.cut I f n i+1 = j+1 at hc
    omega
  · intro h
    have hc : V19BranchExecution.answerAt G n i = j+1 := congrArg (·+1) h
    rw [← hc]
    exact scheduled_answer G n i

/-- The root-bank allowance charges exactly the enabled root copies whose
digest exchanges have already completed. -/
theorem usedBefore_rootCost_eq (W j : ℕ) :
    usedBefore (rootCost I f n component W) j =
      (completedRoots I f n component j).card * (W-1) := by
  induction j with
  | zero => simp [usedBefore,completedRoots]
  | succ j ih =>
    rw [usedBefore,ih]
    by_cases off : (scheduled G n (j+1)).any active = false
    · have same : completedRoots I f n component (j+1) = completedRoots I f n component j := by
        ext i
        simp only [completedRoots,Finset.mem_filter,Finset.mem_univ,true_and]
        refine ⟨?_,fun h => ⟨h.1,by omega⟩⟩
        rintro ⟨enabled,earlier⟩
        refine ⟨enabled,?_⟩
        by_contra! notEarlier
        have h : OwfCommit.V19RootCoverage.cut I f n i = j := by omega
        rw [(scheduled_cut I f n i j).2 h] at off
        simp [enabled] at off
      rw [same]
      simp [rootCost,off]
    · cases h : scheduled G n (j+1) with
      | none => simp [h] at off
      | some i =>
        have enabled : active i = true := by simpa [h] using off
        have clock := (scheduled_cut I f n i j).1 h
        have same : completedRoots I f n component (j+1) = insert i (completedRoots I f n component j) := by
          ext k
          simp only [completedRoots,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨activeK,earlier⟩
            by_cases old : OwfCommit.V19RootCoverage.cut I f n k < j
            · exact Or.inr ⟨activeK,old⟩
            · have atCut : OwfCommit.V19RootCoverage.cut I f n k = j := by omega
              have sameSome := ((scheduled_cut I f n k j).2 atCut).symm.trans h
              exact Or.inl (Option.some.inj sameSome)
          · rintro (rfl | ⟨old,h₀⟩)
            · exact ⟨enabled,by omega⟩
            · exact ⟨old,by omega⟩
        have absent : i ∉ completedRoots I f n component j := by
          simp [completedRoots,clock]
        rw [same,Finset.card_insert_of_notMem absent]
        simp [rootCost,h,enabled,Nat.add_mul]

/-- Chronological position bounds the number of earlier root stops, even
when only a subset of copies is enabled. -/
theorem usedBefore_rootCost_le (W : ℕ) (i : Copy I f n) :
    usedBefore (rootCost I f n component W) (OwfCommit.V19RootCoverage.cut I f n i) ≤ i.val*(W-1) := by
  rw [usedBefore_rootCost_eq]
  apply Nat.mul_le_mul_right
  let embed : ↥(completedRoots I f n component (OwfCommit.V19RootCoverage.cut I f n i)) → Fin i.val :=
    fun k => ⟨k.val.val,by
      have earlier := (Finset.mem_filter.mp k.property).2.2
      by_contra! late
      have mul := Nat.mul_le_mul_right ((Grid I f).copies.span n) late
      change k.val.val * (Grid I f).copies.span n + (Grid I f).firstRounds n <
        i.val * (Grid I f).copies.span n + (Grid I f).firstRounds n at earlier
      omega⟩
  have injective : Function.Injective embed := by
    intro k l h
    apply Subtype.ext
    have hv : (embed k).val = (embed l).val := congrArg Fin.val h
    change k.val.val = l.val.val at hv
    exact Fin.ext hv
  simpa using Fintype.card_le_of_injective embed injective

/-- Reserving `W` slots per scheduled copy covers its current stop range
as well as the already charged earlier roots. -/
theorem root_capacity (W : ℕ) (i : Copy I f n) :
    usedBefore (rootCost I f n component W) (OwfCommit.V19RootCoverage.cut I f n i) + W ≤
      (Grid I f).copies.count n * W := by
  calc
    _ ≤ i.val*(W-1)+W := Nat.add_le_add_right (usedBefore_rootCost_le I f n component W i) W
    _ ≤ i.val*W+W := Nat.add_le_add_right (Nat.mul_le_mul_left i.val (Nat.sub_le _ _)) W
    _ = (i.val+1)*W := by simp [Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.isLt)

theorem usedBefore_rootCost_first (W : ℕ) (i : Copy I f n) (first : i.val = 0) :
    usedBefore (rootCost I f n component W) (OwfCommit.V19RootCoverage.cut I f n i) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa [first] using usedBefore_rootCost_le I f n component W i
/-- Copy-number zero is sufficient, but an inactive initial segment also
leaves the root-bank allowance at zero. -/
theorem usedBefore_rootCost_zero_of_no_prior (W : ℕ) (i : Copy I f n)
    (off : ∀ k : Copy I f n, k.val < i.val → active k = false) :
    usedBefore (rootCost I f n component W) (OwfCommit.V19RootCoverage.cut I f n i) = 0 := by
  rw [usedBefore_rootCost_eq]
  have empty : completedRoots I f n component (OwfCommit.V19RootCoverage.cut I f n i) = ∅ := by
    ext k
    simp only [completedRoots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rintro ⟨enabled,earlier⟩
    have earlierCopy : k.val < i.val := by
      by_contra! late
      have mul := Nat.mul_le_mul_right ((Grid I f).copies.span n) late
      change k.val * (Grid I f).copies.span n + (Grid I f).firstRounds n <
        i.val * (Grid I f).copies.span n + (Grid I f).firstRounds n at earlier
      omega
    rw [off k earlierCopy] at enabled
    contradiction
  simp [empty]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1800 in
/-- Before the first enabled root, the actual preRootLaw needs only
capture and native send preservation. No hypothesis on a root posterior
is used, since the guarded recorder has not run any root yet. -/
theorem first_enabled_preRoot_preserves
    (start : good 0 C.initial)
    (capture : ∀ j (p : Row D₀), good 0 p.state →
      ∀ msg mem σ, some (msg,mem,σ) ∈ (((D₀).capture j p.transcript p.control p.memory).run p.state).support →
        good 0 σ)
    (send : ∀ j t c (ρ : State C.memory), good 0 ρ →
      ∀ msg ctrl σ, some (msg,ctrl,σ) ∈ ((C.send j t c).run ρ).support → good 0 σ)
    (i : Copy I f n) (first : ∀ k : Copy I f n, k.val < i.val → active k = false) {m}
    (seen : some m ∈ (V19RootCoverage.preRootLaw I f C n normal ops initial root component i (W := W)).support) :
    good 0 m.state := by
  let limit := OwfCommit.V19RootCoverage.cut I f n i
  let inv : ℕ → State C.memory → Prop := fun _ ρ => good 0 ρ
  have postOff (j : ℕ) (earlier : j < limit) : (scheduled G n (j+1)).any active = false := by
    cases h : scheduled G n (j+1) with
    | none => simp
    | some k =>
      have rootEarlier : k.val < i.val := by
        have cutEq := (scheduled_cut I f n k j).1 h
        have cutEarlier : OwfCommit.V19RootCoverage.cut I f n k < OwfCommit.V19RootCoverage.cut I f n i := by
          exact cutEq.symm ▸ earlier
        by_contra! late
        have mul := Nat.mul_le_mul_right ((Grid I f).copies.span n) late
        change k.val * (Grid I f).copies.span n + (Grid I f).firstRounds n <
          i.val * (Grid I f).copies.span n + (Grid I f).firstRounds n at cutEarlier
        omega
      simp [first k rootEarlier]
  have step (j : ℕ) (earlier : j < limit) (p : Row D₀) (ready : inv j p.state)
      (e : Emission D₀) (live : some e ∈ (emit D₀ j p).support) : inv (j+1) e.state := by
    have noRoot := V19SourceAbort.emit_no_post (F := F) (W := W) G n
      (V19OrderedRecorder.SourceClock.native I.wire f n normal) active ops initial root some j (postOff j earlier) p
    change emit D₀ j p = emitBefore D₀ j p at noRoot
    rw [noRoot] at live
    exact emitBefore_preserves D₀ inv (fun j p _ => capture j p) (fun j t c _ => send j t c) j p j ready live
  unfold V19RootCoverage.preRootLaw at seen
  obtain ⟨past,_,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨p,hp,sent⟩ := (PMF.mem_support_bind_iff _ _ _).mp after
  rcases p with _ | p
  · simp [V19RootCoverage.sendAtMask,PMF.support_pure] at sent
  · have prior := bounded_pruned_preserves D₀ inv G n (V19Abort.rule I.wire f) limit start step
      (OwfCommit.V19RootCoverage.choose I f C n normal ops initial root component (W := W)) active _ limit le_rfl hp
    change some m ∈ (V19PostMaskCut.sendMask limit p.transcript (p.control,p.state) p.memory).support at sent
    unfold V19PostMaskCut.sendMask at sent
    obtain ⟨out,hout,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp sent
    rcases out with _ | ⟨msg,ctrl,σ⟩
    · cases eq
    · cases Option.some.inj eq
      exact send limit p.transcript p.control p.state prior msg ctrl σ hout
section Sector

open V19CommonRootReachSource

variable {slots : ℕ} (sector : Fin slots → Fin C.memory → Prop)

/-- Matrix support is imposed only on the slots still available. -/
def SectorWindow (used : ℕ) (ρ : State C.memory) : Prop :=
  ∀ j : Fin slots, j.val+used < slots → Supported (sector j) ρ.density

local notation "window" => (SectorWindow C sector)
local notation "Loc" => (fun i t ctrl j => Local (sector j) (ops i t ctrl))

private theorem sector_capture (locality : ∀ i t ctrl j, Loc i t ctrl j) (j : ℕ) (p : Row D₀)
    (used : ℕ) (ready : window used p.state) (msg : Message) (mem : (D₀).Memory) (σ : State C.memory)
    (seen : some (msg,mem,σ) ∈ (((D₀).capture j p.transcript p.control p.memory).run p.state).support) :
    window used σ := by
  intro a fit
  exact guarded_supported (F := F) (W := W) G n (V19OrderedRecorder.SourceClock.native I.wire f n normal)
    active ops (sector a) (fun i t ctrl => locality i t ctrl a) j p.transcript p.control p.memory p.state
      (ready a fit) seen

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1600 in
/-- The real first public pre-root law needs the source branch matrices
and ordinary-sender locality. The prefix has run no earlier root. -/
theorem first_preRoot_sector (locality : ∀ i t ctrl j, Loc i t ctrl j)
    (start : window 0 C.initial)
    (send : ∀ j t c (ρ : State C.memory), window 0 ρ →
      ∀ msg ctrl σ, some (msg,ctrl,σ) ∈ ((C.send j t c).run ρ).support → window 0 σ)
    (i : Copy I f n) (first : ∀ k : Copy I f n, k.val < i.val → active k = false) {m}
    (seen : some m ∈ (V19RootCoverage.preRootLaw I f C n normal ops initial root component i (W := W)).support) :
    window 0 m.state :=
  first_enabled_preRoot_preserves I f C n normal ops initial root component window start
    (fun j p => sector_capture I f C n normal ops initial root component sector locality j p 0) send i first seen

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1600 in
/-- Matrix-local source cycles preserve the window through the full public
prefix. Earlier roots are accounted for at their actual stop outcomes. -/
theorem preRoot_sector (locality : ∀ i t ctrl j, Loc i t ctrl j)
    (start : window 0 C.initial)
    (send : ∀ j t c used (ρ : State C.memory), window used ρ →
      ∀ msg ctrl σ, some (msg,ctrl,σ) ∈ ((C.send j t c).run ρ).support → window used σ)
    (rootStep : ∀ i t mask ctrl source used (ρ : State C.memory), window used ρ →
      ∀ (z : StoppedOutcome Ω E (Bits (F.width n)) W) σ,
        (z,σ) ∈ (measured ((root i t mask ctrl source).liveStopped W) ρ).support → window (used+z.2.1.val) σ)
    (i : Copy I f n) {m}
    (seen : some m ∈ (V19RootCoverage.preRootLaw I f C n normal ops initial root component i (W := W)).support) :
    window (usedBefore (rootCost I f n component W) (OwfCommit.V19RootCoverage.cut I f n i)) m.state :=
  preRoot_preserves I f C n normal ops initial root component window start
    (fun u v _ le ready j fit => ready j (by omega))
    (sector_capture I f C n normal ops initial root component sector locality) send rootStep i seen

end Sector

end Native

end
end OwfCommit.V19CommonRootReachInduct
