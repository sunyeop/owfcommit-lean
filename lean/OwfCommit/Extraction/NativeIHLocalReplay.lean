import OwfCommit.Extraction.NativeIHRecordedReplay
import OwfCommit.Recording.RecorderBranchMaps

/-!
# Replaying the recorder after interactive hashing

Each checkpoint carries the state prepared by the interaction. Agreement on initialization,
local transitions and the two observation tests gives the same joint distribution of records
after averaging over checkpoints.
-/
namespace OwfCommit.NativeIHLocalReplay

open InteractiveHashing ClassicalInteraction NativeIHSource NativeIHRecordedReplay NativeSourcePair
open SourceStopExecution SourceStopExecution.Recorder RecorderLinearReplay
open scoped Classical ENNReal
noncomputable section

variable {Θ State : Type} {u m k T sites padded d estimates seeds indices fingerprints : ℕ}
  (P : Program Θ State u m k T sites padded d estimates seeds indices fingerprints)
  [Nonempty (Fin seeds)]

private def attach {A : Type} (ctrl : P.Control) : Option (A × State) →
    Option (A × (P.Control × State)) := Option.map fun p => (p.1,ctrl,p.2)

omit [Nonempty (Fin seeds)] in
private theorem controlled_bit (ctrl : P.Control) (pos : ℕ) (s : State) (row : Message) :
    P.controlledSender.bit pos (ctrl,s) row =
      ((P.sender ctrl.1 ctrl.2).bit pos s row).map (attach P ctrl) := by
  unfold Sender.bit Program.controlledSender
  dsimp only
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext response
  rcases response with _ | ⟨msg,s'⟩
  · rfl
  · rcases msg with _ | ⟨b, _ | ⟨b',msg⟩⟩ <;> rfl

omit [Nonempty (Fin seeds)] in
theorem controlled_run (ctrl : P.Control) (rounds width pos : ℕ) (s : State) :
    P.controlledSender.run rounds width pos (ctrl,s) =
      ((P.sender ctrl.1 ctrl.2).run rounds width pos s).map (attach P ctrl) := by
  induction rounds generalizing pos s with
  | zero => simp [Sender.run, PMF.pure_map, attach]
  | succ rounds ih =>
    simp only [Sender.run, PMF.map_bind, controlled_bit, PMF.bind_map]
    congr 1
    funext row
    congr 1
    funext response
    rcases response with _ | ⟨bit, s'⟩
    · simp [attach, PMF.pure_map]
    · change ((P.controlledSender.run rounds width (pos+1) (ctrl,s')).map
          (Option.map fun p => (((row,bit),p.1),p.2))) = _
      rw [ih, PMF.map_comp, PMF.map_comp]
      congr 1
      funext answer
      cases answer <;> rfl

abbrev Prepared := Σ θ : Θ, PublicTranscript m k × Ready (sites := sites) (padded := padded)
  (d := d) (estimates := estimates) (indices := indices) P.format θ

/-- Actual pre-IH preparation, classical IH messages, and local completion
up to the first selected recording. The hidden public choice is unchanged. -/
def prepareAt (θ : Θ) (c : Choice T sites padded) : PMF (Option (Prepared P)) :=
  (P.prepare θ c).bind fun
    | none => PMF.pure none
    | some s => ((P.sender θ c).run m k 0 s).bind fun
      | none => PMF.pure none
      | some (τ,s') => (P.complete θ c τ s').map (Option.map fun B => ⟨θ,τ,B⟩)

theorem runAt_prepare (θ : Θ) (c : Choice T sites padded) :
    runAt P θ c = (prepareAt P θ c).bind fun
      | none => PMF.pure none
      | some ⟨θ',τ,B⟩ => P.pairAfter (θ',c) τ B := by
  unfold runAt prepareAt
  rw [PMF.bind_map, PMF.bind_bind]
  congr 1
  funext prepared
  rcases prepared with _ | s
  · simp [Program.afterPrefix]
  · change (P.controlledSender.run m k 0 ((θ,c),s)).bind _ = _
    rw [controlled_run, PMF.bind_map, PMF.bind_bind]
    congr 1
    funext response
    rcases response with _ | ⟨τ,s'⟩
    · simp [attach]
    · simp only [attach, Function.comp_apply, Option.map_some, PMF.bind_map]
      congr 1
      funext ready
      cases ready <;> rfl

variable {P}

theorem run_logged {A O : Type} (K : Kernel A O padded) (s : A)
    (log : Kernel.Log (Outcome := O) (padded := padded)) (T : ℕ) (tape : Fin T → Fin padded) :
    K.logged.run (s,log) T tape = K.run s T tape := by
  induction T generalizing s log with
  | zero => rfl
  | succ n ih =>
    rw [Kernel.run, Kernel.run]
    simp only [Kernel.logged]
    congr 1
    funext o
    have previous := ih (K.advance s (tape 0) o) (log ++ [(tape 0,o)]) (Fin.tail tape)
    simpa only [Kernel.logged, previous] using congrArg
      (fun p : PMF (Fin n → O) => p.map (@Fin.cons n (fun _ => O) o)) previous

theorem pairAfter_readout (c : Choice T sites padded) (row : Prepared P) :
    (P.pairAfter (row.1,c) row.2.1 row.2.2).map (liveReadout P) =
      recordedAt (row.2.2.operationsAt c.site P.index row.2.1) row.2.2.start c := by
  let R := row.2.2.operationsAt c.site P.index row.2.1
  let K := R.kernel.logged
  let s := (row.2.2.start, ([] : Kernel.Log (padded := padded)
    (Outcome := Outcome estimates seeds indices fingerprints)))
  let project : Option (PairRun (Logged d padded estimates seeds indices fingerprints)
      (Outcome estimates seeds indices fingerprints) (Observed seeds indices fingerprints)) → _
    | none => Records.abort
    | some r => record R c.source (Operations.observed r.first) r.last
  have measured (p : Logged d padded estimates seeds indices fingerprints) :
      (terminal R p.1).map (terminalRead R c.source) =
        (K.draw p (c.schedule c.slots.2)).map Operations.observed := by
    rw [c.schedule_last]
    exact terminal_observed R p.1 c.source
  have replaceLast := pairTo_mapLast K (fun p _ => terminal R p.1)
    (fun p j => (K.draw p j).map Operations.observed) (terminalRead R c.source)
    s c.schedule c.slots.1 c.slots.2 measured
  have coarseLast := pairTo_mapLast K K.draw
    (fun p j => (K.draw p j).map Operations.observed) Operations.observed
    s c.schedule c.slots.1 c.slots.2 (fun _ => rfl)
  rw [pairTo_draw K s c.schedule c.slots.1 c.slots.2 c.ordered] at coarseLast
  have seen := congrArg (PMF.map project) (replaceLast.trans coarseLast.symm)
  simp only [PMF.map_comp] at seen
  rw [Program.pairAfter, PMF.map_comp, recordedAt]
  convert seen using 2
  · funext q
    cases q <;> rfl
  · rfl

variable {e : ℕ} {Image : Type}
  (R : Operations sites padded e estimates seeds indices fingerprints Image) (start : Memory e)

theorem recordedAt_run (c : Choice T sites padded) :
    recordedAt R start c = (R.kernel.run start T c.schedule).map fun out =>
      record R c.source (Operations.observed (out c.slots.1)) (Operations.observed (out c.slots.2)) := by
  unfold recordedAt
  rw [run_logged]

/-- The existing untagged recorder fixes both analysis flags as functions
of the raw observations. Private flags alone cannot change that law. -/
theorem recordedAt_flags (c : Choice T sites padded) (r : Records seeds indices fingerprints)
    (positive : recordedAt R start c r ≠ 0) :
    r.firstPositive = R.positiveObserved c.source r.first ∧
      r.lastPositive = R.positiveObserved c.source r.last := by
  rw [recordedAt_run] at positive
  by_contra bad
  apply positive
  have ne (out : Fin T → Outcome estimates seeds indices fingerprints) :
      r ≠ record R c.source (Operations.observed (out c.slots.1))
        (Operations.observed (out c.slots.2)) := by
    intro eq
    apply bad
    rw [eq]
    exact ⟨rfl,rfl⟩
  simp [PMF.map_apply, ne]

def checkpoints (context : PMF Θ) (c : Choice T sites padded) : PMF (Option (Prepared P)) :=
  context.bind fun θ => prepareAt P θ c

theorem readout_checkpoints (context : PMF Θ) (c : Choice T sites padded) :
    (context.bind fun θ => (runAt P θ c).map (liveReadout P)) =
      (checkpoints (P := P) context c).bind fun
        | none => PMF.pure Records.abort
        | some row => recordedAt (row.2.2.operationsAt c.site P.index row.2.1) row.2.2.start c := by
  rw [checkpoints, PMF.bind_bind]
  congr 1
  funext θ
  rw [runAt_prepare, PMF.map_bind]
  congr 1
  funext row
  cases row with
  | none => simp [PMF.pure_map, liveReadout]
  | some row => exact pairAfter_readout c row

/-- Each finite checkpoint code carries the actual input state of the
single recorder. Gates are compared only on the encoded blocks, and the
marks compare the interpretation of a raw record at the selected site. -/
structure CheckpointReplay (context : PMF Θ) (H : Type) [Fintype H] where
  encode : Choice T sites padded → Option (Prepared P) → H
  memory : Choice T sites padded → H → Memory e
  initial : ∀ c, Blocks.ofMemory start =
    ∑ h, ((checkpoints (P := P) context c).map (encode c) h).toReal •
      Blocks.ofMemory (memory c h)
  abort : ∀ c, checkpoints (P := P) context c none ≠ 0 → ∀ j,
    R.kernel.draw (memory c (encode c none)) j = PMF.pure none
  actions : ∀ (c : Choice T sites padded) (row : Prepared P),
    checkpoints (P := P) context c (some row) ≠ 0 →
      let S := row.2.2.operationsAt c.site P.index row.2.1
      ∃ E : Blocks d →ₗ[ℝ] Blocks e,
        E (Blocks.ofMemory row.2.2.start) = Blocks.ofMemory (memory c (encode c (some row))) ∧
        (∀ j o ρ, E ((RecorderBranchMaps.localActions S).transition j o ρ) =
          (RecorderBranchMaps.localActions R).transition j o (E ρ)) ∧
        (∀ ρ, Blocks.mass (E ρ) = Blocks.mass ρ) ∧
        (∀ out, S.kernel.run row.2.2.start T c.schedule out ≠ 0 →
          ∀ j, j = c.slots.1 ∨ j = c.slots.2 →
            S.positiveObserved c.source (Operations.observed (out j)) =
              R.positiveObserved c.source (Operations.observed (out j)))

variable {R start} {context : PMF Θ} {H : Type} [Fintype H]

private theorem run_stopped (s : Memory e) (T : ℕ) (tape : Fin T → Fin padded)
    (draw : ∀ j, R.kernel.draw s j = PMF.pure none) :
    R.kernel.run s T tape = PMF.pure (fun _ => Option.none) := by
  induction T generalizing s with
  | zero =>
    change PMF.pure (Fin.elim0 : Fin 0 → Outcome estimates seeds indices fingerprints) = _
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Kernel.run, draw, PMF.pure_bind]
    have stopped_draw (j : Fin padded) :
        R.kernel.draw (R.kernel.advance s (tape 0) Option.none) j = PMF.pure Option.none := by
      simp [Operations.kernel, Operations.advance, Operations.draw]
    rw [ih _ _ stopped_draw, PMF.pure_map]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- Local gate and initialization agreement imply the whole joint replay
law after the actual preparation mixture, with no two-record premise. -/
theorem CheckpointReplay.toMixtureReplay (D : CheckpointReplay (P := P) R start context H) :
    MixtureReplay P R start context where
  observations c := by
    let M := RecorderBranchMaps.localActions R
    rw [readout_checkpoints, recordedAt_run, M.run_mixture _ _ start (D.initial c), PMF.map_bind,
      PMF.bind_map]
    ext q
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr
    intro row
    by_cases zero : checkpoints (P := P) context c row = 0
    · simp [zero]
    · congr 1
      cases row with
      | none =>
        rw [Function.comp_apply, run_stopped _ _ _ (D.abort c zero), PMF.pure_map]
        rfl
      | some row =>
        obtain ⟨E,initialized,action,tr,marks⟩ := D.actions c row zero
        let S := row.2.2.operationsAt c.site P.index row.2.1
        let L := RecorderBranchMaps.localActions S
        have same := L.run_agree M E _ _ initialized action tr T c.schedule
        change recordedAt S row.2.2.start c q = _
        rw [recordedAt_run, Function.comp_apply, ← same, PMF.map_apply, PMF.map_apply]
        apply tsum_congr
        intro out
        by_cases support : S.kernel.run row.2.2.start T c.schedule out = 0
        · simp [support]
        · have first : S.positiveObserved c.source (Operations.observed (out c.slots.1)) = _ :=
            marks out support c.slots.1 (Or.inl rfl)
          have last : S.positiveObserved c.source (Operations.observed (out c.slots.2)) = _ :=
            marks out support c.slots.2 (Or.inr rfl)
          simp only [record, first, last]
          split <;> simp_all

end
end OwfCommit.NativeIHLocalReplay
