import NativePairReadout
import V19CHVSourceInput

/-! The target-independent two-opening oracle after the honest IH transcript.
The first measurement is coarse, and only the second returns a full witness. -/
namespace OwfCommit.V19CHVJointOracle

open ClassicalInteraction ProverInstruments V19HeavyParentInstrument V19RecorderInstrument
open SourceStopExecution SourceStopExecution.Recorder NativeSourcePair
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19SourceInstrument.cycle OwfCommit.V19SourceInstrument.raw
  OwfCommit.V19SourceInstrument.cycle_bind OwfCommit.V19SourceInstrument.continues
  OwfCommit.V19SourceInstrument.advance_alive from V19SourceInstrument
open private OwfCommit.V19CHVSourceInput.reportMap OwfCommit.V19CHVSourceInput.run_reportMap
  OwfCommit.V19CHVSourceInput.run_continue from V19CHVSourceInput
open private OwfCommit.V19CausalIH.singleton from V19CausalIH

def labels {X : Type} {d : ℕ} (P : Program X d) (ρ : State d) : PMF X :=
  (P.run ρ).map Prod.fst

private theorem labels_continue {X Y : Type} {d : ℕ} (P : Program X d) (next : X → Program Y d)
    (ρ : State d) :
    labels (P.continueWith next) ρ = (P.run ρ).bind fun a => labels (next a.1) a.2 := by
  unfold labels
  rw [Program.run_continueWith, PMF.map_bind]

private theorem labels_report {X Y : Type} {d : ℕ} (P : Program X d) (f : X → Y) (ρ : State d) :
    labels (OwfCommit.V19CHVSourceInput.reportMap P f) ρ = (labels P ρ).map f := by
  simp only [labels,Program.run,OwfCommit.V19CHVSourceInput.reportMap,PMF.map_comp,Function.comp_def]
  rfl

private theorem labels_instrument {X : Type} [Fintype X] {d : ℕ} (I : Instrument X d) (ρ : State d) :
    labels (Program.ofInstrument I) ρ = Quantum.law I ρ := by
  rw [labels,Program.run_ofInstrument,measured_labels]

@[simp] private theorem labels_pure {X : Type} {d : ℕ} (x : X) (ρ : State d) :
    labels (Program.pure x d) ρ = PMF.pure x := by simp [labels,PMF.pure_map]

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)
  [Nonempty (Fin seeds)]

private abbrev First := Outcome estimates seeds indices fingerprints
private abbrev Last := Final d estimates seeds
private abbrev Saved := Logged d padded estimates seeds indices fingerprints
private abbrev K := R.kernel.logged

private def lastAfter (e : Option (Fin estimates)) :
    Program (Last (d := d) (estimates := estimates) (seeds := seeds)) d :=
  match e with
  | none => Program.pure none d
  | some e =>
    (Program.ofInstrument (RecorderInstrument.applyGate R.lookahead)).continueWith fun _ =>
      (Program.draw (PMF.uniformOfFintype (Fin seeds)) d).continueWith fun g =>
        OwfCommit.V19CHVSourceInput.reportMap (Program.ofInstrument (Quantum.measure id))
          (fun w : Fin d => some (e,g,w))

/-- At the second slot run the actual estimate and lookahead, draw the
independent fingerprint seed, and measure the original full basis. -/
def lastProgram (alive : Bool) : Program (Last (d := d) (estimates := estimates) (seeds := seeds)) d :=
  if alive then (Program.ofInstrument R.estimate).continueWith (lastAfter R)
  else Program.pure none d

private theorem lastAfter_law (ρ : State d) (e : Fin estimates) :
    labels (lastAfter R (some e)) ρ = witnessRead (seeds := seeds) e (Quantum.rotate R.lookahead ρ) := by
  simp only [lastAfter,labels_continue,Program.run_ofInstrument,V19SourceInstrument.measured_applyGate,
    PMF.pure_bind,Program.run_draw,PMF.bind_map,Function.comp_def,labels_report,labels_instrument,witnessRead]
  rfl

theorem lastProgram_law (s : Memory d) : labels (lastProgram R s.alive) s.state = terminal R s := by
  cases alive : s.alive
  · simp [lastProgram,alive,terminal,Operations.stopEstimate]
  · simp only [lastProgram,ite_true]
    rw [labels_continue,Program.run_ofInstrument,measured,PMF.bind_map]
    unfold terminal Operations.stopEstimate
    simp only [alive,Bool.not_true,Bool.false_eq_true,ite_false,PMF.bind_map,Function.comp_def]
    apply congrArg ((Quantum.law R.estimate s.state).bind)
    funext e
    cases e with
    | none => exact labels_pure _ _
    | some e => exact lastAfter_law R _ e

private def withCycle {X : Type} (alive : Bool) (c : Fin padded)
    (next : First (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints) →
      Program X d) : Program X d :=
  (Program.ofInstrument (OwfCommit.V19SourceInstrument.cycle R alive c)).continueWith
    (next ∘ OwfCommit.V19SourceInstrument.raw)

private theorem withCycle_law {X : Type} (s : Memory d) (c : Fin padded)
    (next : First (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints) →
      Program X d) (dead : ∀ ρ, labels (next none) ρ = labels (next none) s.state) :
    labels (withCycle R s.alive c next) s.state =
      (R.draw s c).bind fun o => labels (next o) (R.advance s c o).state := by
  rw [withCycle,labels_continue,Program.run_ofInstrument]
  exact OwfCommit.V19SourceInstrument.cycle_bind R s c (fun o ρ => labels (next o) ρ) dead

private theorem withCycle_dead {X : Type} (c : Fin padded)
    (next : First (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints) →
      Program X d) (ρ : State d) :
    labels (withCycle R false c next) ρ = labels (next none) ρ := by
  simp [withCycle,labels_continue,OwfCommit.V19SourceInstrument.cycle,Program.run_ofInstrument,
    V19SourceInstrument.measured_sample,PMF.pure_map,Function.comp_def,OwfCommit.V19SourceInstrument.raw]

private def lastAt (alive : Bool) : (T : ℕ) → (Fin T → Fin padded) → Fin T →
    Program (Last (d := d) (estimates := estimates) (seeds := seeds)) d
  | 0, _, j => j.elim0
  | T+1, tape, j => Fin.cases (lastProgram R alive)
      (fun k => withCycle R alive (tape 0) fun o =>
        lastAt (OwfCommit.V19SourceInstrument.continues o) T (Fin.tail tape) k) j

private theorem lastAt_dead {T : ℕ} (tape : Fin T → Fin padded) (j : Fin T) (ρ : State d) :
    labels (lastAt R false T tape j) ρ = PMF.pure none := by
  induction T with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [lastAt,lastProgram]
    · simpa only [lastAt,Fin.cases_succ,withCycle_dead,OwfCommit.V19SourceInstrument.continues,Option.any_none]
        using ih (Fin.tail tape) j

private theorem lastAt_law {T : ℕ} (s : Saved (d := d) (padded := padded) (estimates := estimates)
    (seeds := seeds) (indices := indices) (fingerprints := fingerprints))
    (tape : Fin T → Fin padded) (j : Fin T) :
    labels (lastAt R s.1.alive T tape j) s.1.state =
      ((K R).checkpoint s T tape j).bind (fun p => terminal R p.1) := by
  induction T generalizing s with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [lastAt,Fin.cases_zero,Kernel.checkpoint,PMF.pure_bind] using lastProgram_law R s.1
    · simp only [lastAt,Fin.cases_succ,Kernel.checkpoint,PMF.bind_bind]
      rw [withCycle_law R s.1 _ _ (by intro ρ; simp [OwfCommit.V19SourceInstrument.continues,lastAt_dead])]
      apply congrArg ((R.draw s.1 (tape 0)).bind)
      funext o
      rw [← OwfCommit.V19SourceInstrument.advance_alive R s.1 (tape 0) o]
      exact ih ((K R).advance s (tape 0) o) (Fin.tail tape) j

private abbrev Pair := Option (First (estimates := estimates) (seeds := seeds) (indices := indices)
  (fingerprints := fingerprints) × Last (d := d) (estimates := estimates) (seeds := seeds))

/-- Continue through the two chosen slots with the actual repair between
them. The first label remains coarse in the coherent path. -/
def pairProgram (alive : Bool) : (T : ℕ) → (Fin T → Fin padded) → Fin T → Fin T →
    Program (Pair (d := d) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints)) d
  | 0, _, i, _ => i.elim0
  | T+1, tape, i, j => Fin.cases (Program.pure none d) (fun k =>
      withCycle R alive (tape 0) fun o =>
        let ok := OwfCommit.V19SourceInstrument.continues o
        Fin.cases
          (OwfCommit.V19CHVSourceInput.reportMap (lastAt R ok T (Fin.tail tape) k) (fun z => some (o,z)))
          (fun l => pairProgram ok T (Fin.tail tape) l k) i) j

private theorem pairProgram_dead {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) (ρ σ : State d) :
    labels (pairProgram R false T tape i j) ρ = labels (pairProgram R false T tape i j) σ := by
  induction T with
  | zero => exact i.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [pairProgram]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [pairProgram,withCycle_dead,labels_report,OwfCommit.V19SourceInstrument.continues,lastAt_dead]
      · simpa only [pairProgram,Fin.cases_succ,withCycle_dead,OwfCommit.V19SourceInstrument.continues,Option.any_none]
          using ih (Fin.tail tape) i j

/-- The finite quantum joint program has the exact native two records,
including aborts and the unconditioned probability of every outcome. -/
theorem pairProgram_law {T : ℕ} (s : Saved (d := d) (padded := padded) (estimates := estimates)
    (seeds := seeds) (indices := indices) (fingerprints := fingerprints))
    (tape : Fin T → Fin padded) (i j : Fin T) :
    labels (pairProgram R s.1.alive T tape i j) s.1.state =
      NativePairReadout.pairRecords (K R) (fun p _ => terminal R p.1) s T tape i j := by
  induction T generalizing s with
  | zero => exact i.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [pairProgram,NativePairReadout.pairRecords]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [pairProgram,NativePairReadout.pairRecords,Fin.cases_succ,Fin.cases_zero]
        rw [withCycle_law R s.1 _ _
          (by intro ρ; simp [labels_report,OwfCommit.V19SourceInstrument.continues,lastAt_dead])]
        apply congrArg ((R.draw s.1 (tape 0)).bind)
        funext o
        rw [← OwfCommit.V19SourceInstrument.advance_alive R s.1 (tape 0) o,labels_report]
        have law := lastAt_law R ((K R).advance s (tape 0) o) (Fin.tail tape) j
        change (labels (lastAt R ((K R).advance s (tape 0) o).1.alive T (Fin.tail tape) j)
          ((K R).advance s (tape 0) o).1.state).map _ = _
        rw [law,PMF.map_bind]
      · simp only [pairProgram,NativePairReadout.pairRecords,Fin.cases_succ]
        rw [withCycle_law R s.1 _ _
          (by intro ρ; exact pairProgram_dead R (Fin.tail tape) i j ρ s.1.state)]
        apply congrArg ((R.draw s.1 (tape 0)).bind)
        funext o
        rw [← OwfCommit.V19SourceInstrument.advance_alive R s.1 (tape 0) o]
        exact ih ((K R).advance s (tape 0) o) (Fin.tail tape) i j

section Honest

open NativeIHSource InteractiveHashing

variable {Θ S : Type} {u m k T : ℕ}
  (P : NativeIHSource.Program Θ S u m k T sites padded d estimates seeds indices fingerprints)

private abbrev Report := NativePairReadout.Readouts (Θ := Θ) (m := m) (k := k) (d := d)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints)

variable (control : P.Control) (τ : PublicTranscript m k)
  (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
    (indices := indices) P.format control.1)

private def readyOperations := B.operationsAt control.2.site P.index τ

/-- Attach the verification and public label map of this very IH transcript.
All gates of the finite program act on the original ready register. -/
def readyProgram : V19HeavyParentInstrument.Program
    (Option (Report (Θ := Θ) (m := m) (k := k) (d := d)
      (seeds := seeds) (indices := indices) (fingerprints := fingerprints))) d :=
  OwfCommit.V19CHVSourceInput.reportMap
    (pairProgram (readyOperations P control τ B) B.start.alive T control.2.schedule
      control.2.slots.1 control.2.slots.2)
    (Option.map fun (first,last) =>
      ⟨control.1,τ,coarseRecord first,
        (fullOpening (readyOperations P control τ B) control.2.site last).map
          (fun o => (o,fingerprintObservation (readyOperations P control τ B) control.2.site o.witness))⟩)

theorem readyProgram_law : labels (readyProgram P control τ B) B.start.state =
    NativePairReadout.readReady P control τ B := by
  rw [readyProgram,labels_report]
  exact congrArg (PMF.map _) (pairProgram_law (readyOperations P control τ B) (B.start,[])
    control.2.schedule control.2.slots.1 control.2.slots.2)

open SourceRootReadout

/-- The implemented oracle's coherent output gives the same full branch
operator. Only the chosen path's Kraus index is traced by recovery. -/
theorem readyProgram_recover {r : ℕ} (ρ : JointOperator d r) (o : (readyProgram P control τ B).Path) :
    InstrumentDilation.recover (readyProgram P control τ B).instrument o
      (InstrumentDilation.apply (readyProgram P control τ B).instrument ρ) =
      (readyProgram P control τ B).instrument.branch o ρ :=
  V19CHVSourceInput.recover_joint (readyProgram P control τ B) ρ o

/-- Run the honest triangular rows on the original controlled sender,
keep its actual completion, then use the finite joint program. -/
def afterHonest : Option (P.Control × S) →
    PMF (Option (Report (Θ := Θ) (m := m) (k := k) (d := d)
      (seeds := seeds) (indices := indices) (fingerprints := fingerprints)))
  | none => PMF.pure none
  | some q =>
    (P.controlledSender.run m k 0 q).bind fun
      | none => PMF.pure none
      | some (τ,ctrl,s) => (P.complete ctrl.1 ctrl.2 τ s).bind fun
        | none => PMF.pure none
        | some B => labels (readyProgram P ctrl τ B) B.start.state

theorem afterHonest_eq (q : Option (P.Control × S)) :
    afterHonest P q = NativePairReadout.afterPrefix P q := by
  cases q with
  | none => rfl
  | some q =>
    unfold afterHonest NativePairReadout.afterPrefix
    apply congrArg ((P.controlledSender.run m k 0 q).bind)
    funext p
    rcases p with _ | ⟨τ,ctrl,s⟩
    · rfl
    · apply congrArg ((P.complete ctrl.1 ctrl.2 τ s).bind)
      funext B
      cases B with
      | none => rfl
      | some B => exact readyProgram_law P ctrl τ B

/-- The native honest parameter is the score of the measured output of
this oracle, with the same pre-IH ensemble and abort mass. -/
theorem pairMass_eq [Nonempty (Fin T)] [Nonempty (Fin padded)] (context : PMF Θ) :
    P.pairMass context =
      ((((P.beforeIH context).bind (afterHonest P)).map P.openingScore) true).toReal := by
  rw [NativePairReadout.pairMass P context]
  rw [show NativePairReadout.afterPrefix P = afterHonest P from (funext (afterHonest_eq P)).symm]

end Honest

section Wire

open InteractiveHashing NativeSenderOpening V19CausalIH

variable (C : Circuit) (live : Transcript → Bool)

/-- The sender's finite path retains the transcript and classical control.
The quantum register stays in the instrument. -/
abbrev WireTag (X : Type) := Option (X × Transcript × C.Control)

def restoreWire {X : Type} (out : WireTag C X × State C.memory) : Option (X × WireState C) :=
  out.1.map fun (x,t,c) => (x,t,c,out.2)

def exchangeProgram (j : ℕ) (t : Transcript) (c : C.Control) (reply : Message)
    (validWord : Message → Bool) : Program (WireTag C Message) C.memory :=
  OwfCommit.V19CHVSourceInput.reportMap (Program.send (C.send j t c)) fun
    | none => none
    | some (word,c') =>
      let t' := t ++ [(word,reply)]
      if validWord word && live t' then some (word,t',c') else none

theorem exchangeProgram_law (j : ℕ) (s : WireState C) (reply : Message) (validWord : Message → Bool) :
    ((exchangeProgram C live j s.1 s.2.1 reply validWord).run s.2.2).map (restoreWire C) =
      wireExchange C live j s reply validWord := by
  rw [exchangeProgram, OwfCommit.V19CHVSourceInput.run_reportMap, wireExchange,
    ← Program.run_send, PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext a
  rcases a with ⟨_ | ⟨word,c⟩,ρ⟩
  · rfl
  · by_cases shape : validWord word = true <;>
      by_cases legal : live (s.1 ++ [(word,reply)]) = true <;>
      simp [restoreWire,shape,legal]

private theorem wireReport {X Y : Type} (P : Program (WireTag C X) C.memory) (f : X → Y)
    (ρ : State C.memory) :
    ((OwfCommit.V19CHVSourceInput.reportMap P (Option.map fun (x,t,c) => (f x,t,c))).run ρ).map
        (restoreWire C) =
      ((P.run ρ).map (restoreWire C)).map (Option.map fun (x,s) => (f x,s)) := by
  rw [OwfCommit.V19CHVSourceInput.run_reportMap, PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext a
  rcases a with ⟨_ | ⟨x,t,c⟩,σ⟩ <;> rfl

/-- On one fixed triangular tape, use the native measured send at each
clock. Prompt, reply, and abort all have the native grammar. -/
def replayProgram : (m k position j : ℕ) → Rows m k → Transcript → C.Control →
    Program (WireTag C (PublicTranscript m k)) C.memory
  | 0, _, _, _, _, t, c => Program.pure (some ((),t,c)) C.memory
  | m+1, k, position, j, (row,tail), t, c =>
    (exchangeProgram C live j t c (encodeRow position row) List.isEmpty).continueWith fun
      | none => Program.pure none C.memory
      | some (_,t',c') =>
        (exchangeProgram C live (j+1) t' c' [] OwfCommit.V19CausalIH.singleton).continueWith fun
          | some ([b],t'',c'') => OwfCommit.V19CHVSourceInput.reportMap
              (replayProgram m k (position+1) (j+2) tail t'' c'')
              (Option.map fun (x,t''',c''') => (((row,b),x),t''',c'''))
          | _ => Program.pure none C.memory

theorem replayProgram_law (m k position j : ℕ) (rows : Rows m k) (s : WireState C) :
    ((replayProgram C live m k position j rows s.1 s.2.1).run s.2.2).map (restoreWire C) =
      wireReplay C live m k position j rows s := by
  induction m generalizing position j s with
  | zero =>
    change ((Program.pure (some ((),s.1,s.2.1) : WireTag C Unit) C.memory).run s.2.2).map
      (restoreWire C) = PMF.pure (some ((),s))
    rw [Program.run_pure,PMF.pure_map]
    rfl
  | succ m ih =>
    rcases rows with ⟨row,tail⟩
    rw [replayProgram, wireReplay, OwfCommit.V19CHVSourceInput.run_continue,
      ← exchangeProgram_law, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext a
    rcases a with ⟨_ | ⟨word,t,c⟩,ρ⟩
    · simp [restoreWire,PMF.pure_map]
    · change _ = (wireExchange C live (j+1) (t,c,ρ) [] OwfCommit.V19CausalIH.singleton).bind
        (fun | some ([b],s'') => (wireReplay C live m k (position+1) (j+2) tail s'').map
                (Option.map fun p => (((row,b),p.1),p.2))
             | _ => PMF.pure none)
      rw [OwfCommit.V19CHVSourceInput.run_continue, ← exchangeProgram_law C live (j+1) (t,c,ρ),
        PMF.bind_map]
      apply congrArg (PMF.bind _)
      funext a
      rcases a with ⟨_ | ⟨word,t,c⟩,σ⟩
      · simp [restoreWire,PMF.pure_map]; rfl
      · rcases word with _ | ⟨b,_ | ⟨b',rest⟩⟩
        · simp [restoreWire,PMF.pure_map]; rfl
        · let add : PublicTranscript m k → PublicTranscript (m+1) k := fun x => ((row,b),x)
          let P := replayProgram C live m k (position+1) (j+2) tail t c
          change ((OwfCommit.V19CHVSourceInput.reportMap P
            (Option.map fun (x,t',c') => (add x,t',c'))).run σ).map (restoreWire C) =
              (wireReplay C live m k (position+1) (j+2) tail (t,c,σ)).map
                (Option.map fun (x,s') => (add x,s'))
          exact (wireReport C P add σ).trans
            (congrArg (PMF.map _) (ih (position+1) (j+2) tail (t,c,σ)))
        · simp [restoreWire,PMF.pure_map]; rfl

@[instance_reducible, local instance] private def rowsFintype (k : ℕ) : (m : ℕ) → Fintype (Rows m k)
  | 0 => (inferInstance : Fintype Unit)
  | m+1 =>
    letI := rowsFintype k m
    inferInstanceAs (Fintype (Bits (k+m) × Rows m k))

/-- Sample the actual honest row tape, then execute the actual sender. -/
def wireProgram (offset m k position : ℕ) (t : Transcript) (c : C.Control) :
    Program (WireTag C (PublicTranscript m k)) C.memory :=
  (Program.draw (NativeIHSource.uniformRows k m) C.memory).continueWith fun rows =>
    replayProgram C live m k position (offset + 2*position) rows t c

theorem wireProgram_law (offset m k position : ℕ) (s : WireState C) :
    ((wireProgram C live offset m k position s.1 s.2.1).run s.2.2).map (restoreWire C) =
      (wireSender C live offset).run m k position s := by
  rw [wireProgram, OwfCommit.V19CHVSourceInput.run_continue, Program.run_draw, PMF.bind_map, wireSender_run]
  exact congrArg (PMF.bind (NativeIHSource.uniformRows k m))
    (funext fun rows => replayProgram_law C live _ _ _ _ rows s)

end Wire

end
end OwfCommit.V19CHVJointOracle
