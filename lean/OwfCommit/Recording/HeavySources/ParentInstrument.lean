import OwfCommit.Recording.HeavySources.CutLaw
import OwfCommit.Recording.Estimates.TrialDilation

/-! The parent interval has a finite instrument even when the sender's
control type is infinite. Finite labels retain the entire branch path. -/
namespace OwfCommit.HeavyParentInstrument

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening
open InstrumentComposition SourceInstrument PreKeyInstrument SourceStopExecution RecorderInstrument SourceRootReadout
open RecorderMarginals
open NativeHonestTree NativeTreeProtocol NativeTape.Reader InteractiveHashing PrivateStopping
open scoped Classical ENNReal

noncomputable section

open private OwfCommit.SourceInstrument.measured_eq_map_of_weighted OwfCommit.SourceInstrument.map_apply_injective from OwfCommit.Extraction.SourceInstrument
open private OwfCommit.SourceInstrument.unitReference_injective OwfCommit.SourceInstrument.branchOperator_smul from OwfCommit.Extraction.SourceInstrument

section Paths

variable {d : ℕ} {A : Type} [Fintype A] {B : A → Type} [∀ a, Fintype (B a)]

/-- Keep each successive Kraus label distinct through the public routing. -/
def keepDependent (I : Instrument A d) (J : ∀ a, Instrument (B a) d) : Instrument (Sigma B) d :=
  thenBranch I (fun a => readout (J a) (Sigma.mk a))

theorem keepDependent_branch (I : Instrument A d) (J : ∀ a, Instrument (B a) d)
    {r : ℕ} (ρ : JointOperator d r) (a : A) (b : B a) :
    (keepDependent I J).branch ⟨a,b⟩ ρ = (J a).branch b (I.branch a ρ) := by
  rw [keepDependent,thenBranch_branch,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · exact readout_embedding_branch (J a) (Sigma.mk a : B a → Sigma B) sigma_mk_injective _ _
  · intro a' _ ne
    rw [readout_branch]
    apply Finset.sum_eq_zero
    intro b' _
    have different : (⟨a',b'⟩ : Sigma B) ≠ ⟨a,b⟩ := fun eq => ne (congrArg Sigma.fst eq)
    simp [different]

theorem measured_keepDependent (I : Instrument A d) (J : ∀ a, Instrument (B a) d) (ρ : State d) :
    measured (keepDependent I J) ρ =
      (measured I ρ).bind fun p => (measured (J p.1) p.2).map fun q => (⟨p.1,q.1⟩,q.2) := by
  let σ (a : A) := Quantum.posterior I ρ a
  let μ := (Quantum.law I ρ).bind fun a => (Quantum.law (J a) (σ a)).map (Sigma.mk a)
  have weight (a : A) (b : B a) : μ ⟨a,b⟩ = Quantum.law I ρ a * Quantum.law (J a) (σ a) b := by
    change ((Quantum.law I ρ).bind fun a' => (Quantum.law (J a') (σ a')).map (Sigma.mk a')) ⟨a,b⟩ = _
    rw [PMF.bind_apply,tsum_eq_single a]
    · rw [OwfCommit.SourceInstrument.map_apply_injective _ _ sigma_mk_injective]
    · intro a' ne
      rw [PMF.map_apply]
      have different (b' : B a') : (⟨a',b'⟩ : Sigma B) ≠ ⟨a,b⟩ := fun eq => ne (congrArg Sigma.fst eq)
      simp [fun b' => Ne.symm (different b')]
  have branchEq (z : Sigma B) :
      (μ z).toReal • (Quantum.posterior (J z.1) (σ z.1) z.2).density =
        branchOperator (keepDependent I J) z ρ.density := by
    obtain ⟨a,b⟩ := z
    have split : branchOperator (keepDependent I J) ⟨a,b⟩ ρ.density =
        branchOperator (J a) b (branchOperator I a ρ.density) := by
      apply OwfCommit.SourceInstrument.unitReference_injective
      rw [← unitReference_branch (keepDependent I J),← unitReference_branch (J a),
        ← unitReference_branch I,keepDependent_branch]
    rw [split,weight,ENNReal.toReal_mul,mul_smul,Quantum.posterior_weight]
    change (Quantum.law I ρ a).toReal • branchOperator (J a) b (σ a).density = _
    rw [← OwfCommit.SourceInstrument.branchOperator_smul]
    exact congrArg (branchOperator (J a) b) (Quantum.posterior_weight I ρ a)
  rw [OwfCommit.SourceInstrument.measured_eq_map_of_weighted _ _ _ _ branchEq]
  simp only [μ,σ,measured,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]

end Paths

/-- The finite path stores enough data to decode the actual classical row
after the instrument has run. The decoder does not affect the state. -/
structure Program (X : Type) (d : ℕ) where
  Path : Type
  pathFintype : Fintype Path
  instrument : @Instrument Path pathFintype d
  report : Path → X

attribute [instance] Program.pathFintype

namespace Program

variable {X Y : Type} {d : ℕ}

def run (P : Program X d) (ρ : State d) : PMF (X × State d) :=
  (measured P.instrument ρ).map (fun out => (P.report out.1,out.2))

theorem run_labels (P : Program X d) (ρ : State d) :
    (P.run ρ).map Prod.fst = (Quantum.law P.instrument ρ).map P.report := by
  rw [← measured_labels,run,PMF.map_comp,PMF.map_comp]
  rfl

def ofInstrument [Fintype X] (I : Instrument X d) : Program X d where
  Path := X
  pathFintype := inferInstance
  instrument := I
  report := id

@[simp] theorem run_ofInstrument [Fintype X] (I : Instrument X d) (ρ : State d) :
    (ofInstrument I).run ρ = measured I ρ := by
  change (measured I ρ).map id = measured I ρ
  exact PMF.map_id _

def continueWith (P : Program X d) (next : X → Program Y d) : Program Y d where
  Path := Σ a : P.Path, (next (P.report a)).Path
  pathFintype := inferInstance
  instrument := keepDependent P.instrument (fun a => (next (P.report a)).instrument)
  report z := (next (P.report z.1)).report z.2

theorem run_continueWith (P : Program X d) (next : X → Program Y d) (ρ : State d) :
    (P.continueWith next).run ρ = (P.run ρ).bind (fun p => (next p.1).run p.2) := by
  unfold run continueWith
  rw [measured_keepDependent]
  simp only [PMF.map_bind,PMF.map_comp,PMF.bind_map,Function.comp_def]

def pure (x : X) (d : ℕ) : Program X d where
  Path := Unit
  pathFintype := inferInstance
  instrument := sample (PMF.pure ()) d
  report _ := x

@[simp] theorem run_pure (x : X) (ρ : State d) : (pure x d).run ρ = PMF.pure (x,ρ) := by
  unfold run pure
  rw [measured_sample,PMF.map_comp,PMF.pure_map]
  rfl

def draw {A : Type} [Fintype A] (law : PMF A) (d : ℕ) : Program A d where
  Path := A
  pathFintype := inferInstance
  instrument := sample law d
  report := id

@[simp] theorem run_draw {A : Type} [Fintype A] (law : PMF A) (ρ : State d) :
    (draw law d).run ρ = law.map (·,ρ) := by
  unfold run draw
  rw [measured_sample,PMF.map_comp]
  rfl

def send {Control : Type} (U : Action Control d) : Program (Option (Message × Control)) d where
  Path := Fin U.outcomes
  pathFintype := inferInstance
  instrument := U.instrument
  report := U.report

theorem run_send {Control : Type} (U : Action Control d) (ρ : State d) :
    ((send U).run ρ).map (fun out => out.1.map (fun (m,c) => (m,c,out.2))) = U.run ρ := by
  have weighted (a : Fin U.outcomes) :
      (U.outcomeLaw ρ a).toReal • (U.posterior ρ a).density = branchOperator U.instrument a ρ.density :=
    U.weighted_posterior ρ a
  unfold run send
  rw [OwfCommit.SourceInstrument.measured_eq_map_of_weighted U.instrument ρ (U.outcomeLaw ρ) (U.posterior ρ) weighted]
  simp only [PMF.map_comp,Action.run,Function.comp_def]

end Program

section Native

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

abbrev Route (C : Circuit) := Option (Transcript × C.Control)

def route (t : Transcript) (word : Message) : Option (Message × C.Control) → Route C
  | none => none
  | some (m,c) =>
    let reply := if R.valid n t && R.senderOK n t m then word else []
    let next := t ++ [(m,reply)]
    if R.valid n next then some (next,c) else none

/-- One guarded native send. Each action outcome is retained, including
different quantum outcomes that report the same public packet. -/
def step (j : ℕ) (word : Message) : Route C → Program (Route C) C.memory
  | none => Program.pure none C.memory
  | some (t,c) =>
    let P := Program.send (C.send j t c)
    { P with report := route R n t word ∘ P.report }

def restore (memory : D.Memory) (z : Route C × State C.memory) : Option (Row D) :=
  z.1.map (fun (t,c) => ⟨t,c,z.2,memory⟩)

/-- Exact one-step equality includes the guard and native posterior. -/
theorem step_law (j : ℕ) (word : Message) (r : Route C) (ρ : State C.memory) (memory : D.Memory) :
    ((step R n j word r).run ρ).map (restore D memory) =
      ParentCountingLaw.step D R n j word (restore D memory (r,ρ)) := by
  rcases r with _ | ⟨t,c⟩
  · simp [step,restore,ParentCountingLaw.step,PMF.pure_map]
  · let U := C.send j t c
    let decode : Option (Message × (C.Control × State C.memory)) → Option (Row D)
      | none => none
      | some (m,c,s) => answer D n R t ⟨m,c,s,memory⟩
          (if R.valid n t && R.senderOK n t m then word else [])
    change ((step R n j word (some (t,c))).run ρ).map (restore D memory) = (U.run ρ).map decode
    rw [← Program.run_send U ρ,PMF.map_comp]
    simp only [step,Program.run,Program.send,PMF.map_comp,Function.comp_def]
    apply congrArg (fun k => (measured U.instrument ρ).map k)
    funext x
    rcases x with ⟨a,s⟩
    cases out : U.report a with
    | none => rfl
    | some mc => rcases mc with ⟨m,c⟩; simp [decode,route,restore,answer]

private theorem run_continue_map {X Y Z : Type} {dim : ℕ} (P : Program X dim)
    (next : X → Program Y dim) (decode : Y × State dim → Z) (ρ : State dim) :
    ((P.continueWith next).run ρ).map decode =
      (P.run ρ).bind fun p => ((next p.1).run p.2).map decode := by
  rw [Program.run_continueWith,PMF.map_bind]

private theorem transfer {X X' : Type} (P : Program (Route C) C.memory)
    (Q : Route C → Program X C.memory) (decode : X × State C.memory → X')
    (stepLaw : PMF (Option (Row D))) (nextLaw : Option (Row D) → PMF X')
    (ρ : State C.memory) (memory : D.Memory)
    (first : (P.run ρ).map (restore D memory) = stepLaw)
    (next : ∀ r σ, ((Q r).run σ).map decode = nextLaw (restore D memory (r,σ))) :
    ((P.continueWith Q).run ρ).map decode = stepLaw.bind nextLaw := by
  rw [run_continue_map,← first,PMF.bind_map]
  exact congrArg ((P.run ρ).bind ·) (funext fun ⟨r,σ⟩ => next r σ)

/-- Draw the native triangular row just before the corresponding sender
exchange. The second exchange supplies the fixed blank acknowledgment. -/
def rows : (remaining k pos j : ℕ) → Route C → Program (Route C) C.memory
  | 0, _, _, _, r => Program.pure r C.memory
  | m+1, k, pos, j, r => (Program.draw (PMF.uniformOfFintype (Bits (k+m))) C.memory).continueWith fun row =>
    (step R n j (encodeRow pos row) r).continueWith fun q =>
      (step R n (j+1) [] q).continueWith (rows m k (pos+1) (j+2))

/-- The physical program for an entire triangular job agrees with the native
fresh-row kernel on the complete row, including abort and posterior. -/
theorem rows_law (m k pos j : ℕ) (r : Route C) (ρ : State C.memory) (memory : D.Memory) :
    ((rows R n m k pos j r).run ρ).map (restore D memory) =
      ParentCountingLaw.freshRows D R n m k pos j (restore D memory (r,ρ)) := by
  induction m generalizing pos j r ρ with
  | zero => simp [rows,ParentCountingLaw.freshRows,PMF.pure_map]
  | succ m ih =>
    rw [rows,ParentCountingLaw.freshRows,run_continue_map,Program.run_draw,PMF.bind_map]
    apply congrArg (PMF.bind (PMF.uniformOfFintype (Bits (k+m))))
    funext row
    apply transfer D _ _ _ _ _ ρ memory (step_law D R n j (encodeRow pos row) r ρ memory)
    intro q σ
    exact transfer D _ _ _ _ _ σ memory (step_law D R n (j+1) [] q σ memory)
      (fun r σ => ih (pos+1) (j+2) r σ)

/-- Repeat the physical triangular jobs in the native chronological order. -/
def jobs : Jobs → ℕ → Route C → Program (Route C) C.memory
  | [], _, r => Program.pure r C.memory
  | (_,N)::tail, j, r => (rows R n N.challenges N.outputWidth 0 j r).continueWith
    (jobs tail (j+N.rounds))

theorem jobs_law (work : Jobs) (j : ℕ) (r : Route C) (ρ : State C.memory) (memory : D.Memory) :
    ((jobs R n work j r).run ρ).map (restore D memory) =
      ParentCountingLaw.freshJobs D R n work j (restore D memory (r,ρ)) := by
  induction work generalizing j r ρ with
  | nil => simp [jobs,ParentCountingLaw.freshJobs,PMF.pure_map]
  | cons job work ih =>
    rcases job with ⟨id,N⟩
    rw [jobs,ParentCountingLaw.freshJobs]
    exact transfer D _ _ _ _ _ ρ memory (rows_law D R n N.challenges N.outputWidth 0 j r ρ memory)
      (fun r σ => ih (j+N.rounds) r σ)

abbrev MaskRoute (C : Circuit) := Option (Transcript × Message × C.Control)

/-- Emit the mask, retaining the preceding public transcript without replying. -/
def maskSend (j : ℕ) : Route C → Program (MaskRoute C) C.memory
  | none => Program.pure none C.memory
  | some (t,c) =>
    let P := Program.send (C.send j t c)
    { Path := P.Path, pathFintype := P.pathFintype, instrument := P.instrument,
      report := fun a => (P.report a).map (fun (m,c) => (t,m,c)) }

def restoreMask (memory : D.Memory) (z : MaskRoute C × State C.memory) :
    Option (PostMaskCut.Masked C D.Memory) :=
  z.1.map (fun (t,m,c) => ⟨t,m,c,z.2,memory⟩)

theorem maskSend_law (j : ℕ) (r : Route C) (ρ : State C.memory) (memory : D.Memory) :
    ((maskSend j r).run ρ).map (restoreMask D memory) =
      (restore D memory (r,ρ)).elim (PMF.pure none) (fun p =>
        PostMaskCut.sendMask j p.transcript (p.control,p.state) p.memory) := by
  rcases r with _ | ⟨t,c⟩
  · simp [maskSend,restore,restoreMask,PMF.pure_map]
  · let U := C.send j t c
    change ((maskSend j (some (t,c))).run ρ).map (restoreMask D memory) =
      (U.run ρ).map (Option.map fun (packet,control,state) => ⟨t,packet,control,state,memory⟩)
    rw [← Program.run_send U ρ,PMF.map_comp]
    simp only [maskSend,Program.run,Program.send,PMF.map_comp,Function.comp_def]
    apply congrArg (fun k => (measured U.instrument ρ).map k)
    funext x
    rcases x with ⟨a,s⟩
    cases U.report a <;> rfl

/-- Compile the complete interval between source recording and root recording. -/
def parentMask (work : Jobs) (first mask : ℕ) (r : Route C) : Program (MaskRoute C) C.memory :=
  (jobs R n work first r).continueWith (maskSend mask)

theorem parentMask_law (work : Jobs) (first mask : ℕ) (r : Route C) (ρ : State C.memory) (memory : D.Memory) :
    ((parentMask R n work first mask r).run ρ).map (restoreMask D memory) =
      (ParentCountingLaw.freshJobs D R n work first (restore D memory (r,ρ))).bind fun p =>
        p.elim (PMF.pure none) (fun p => PostMaskCut.sendMask mask p.transcript (p.control,p.state) p.memory) := by
  exact transfer D _ _ _ _ _ ρ memory (jobs_law D R n work first r ρ memory)
    (fun r σ => maskSend_law D mask r σ memory)

/-- Attach a terminal instrument controlled by the actual mask report.
The earlier Kraus path remains in the workspace even when its public
projection agrees with another path. -/
def withTerminal {X : Type} [Fintype X] (abort : X)
    (T : Transcript → Message → C.Control → Instrument X C.memory)
    (P : Program (MaskRoute C) C.memory) : Program X C.memory :=
  P.continueWith fun r => r.elim (Program.pure abort C.memory) (fun (t,m,c) => Program.ofInstrument (T t m c))

theorem withTerminal_law {X : Type} [Fintype X] (abort : X)
    (T : Transcript → Message → C.Control → Instrument X C.memory)
    (P : Program (MaskRoute C) C.memory) (ρ : State C.memory) (memory : D.Memory) :
    ((withTerminal abort T P).run ρ).map Prod.fst = ((P.run ρ).map (restoreMask D memory)).bind fun out =>
      out.elim (PMF.pure abort) (fun m => Quantum.law (T m.transcript m.packet m.control) m.state) := by
  rw [withTerminal,run_continue_map,PMF.bind_map]
  apply congrArg (PMF.bind (P.run ρ))
  funext z
  rcases z with ⟨_ | ⟨t,m,c⟩,σ⟩ <;>
    simp [restoreMask,PMF.pure_map,measured_labels]

end Native

section Selected

open PublicHashKey
open private OwfCommit.HeavyCutLaw.recording from OwfCommit.Recording.HeavySources.CutLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)

/-- The finite instrument from the selected native source cut through the
emission of that copy's mask. -/
def atCopy (normal : (A I f).normal n = true) (i : Copy I f n) (r : Route C) :
    Program (MaskRoute C) C.memory :=
  parentMask (ExchangeGrammar.rule I.wire f) n (ParentJobCoins.jobs I.wire f n normal i)
    (FreshParent.sourceCut I.wire f n normal i) (PreKeyExecution.boundary (A I f) n i) r

variable (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Raw := RawSource.Raw T padded estimates seeds indices fingerprints

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Fin ((A I f).componentsPred n + 1)) (i : Copy I f n)

local notation "D₀" => (OwfCommit.HeavyCutLaw.recording I f C n normal ops init base component (W := W))

theorem toMask_eq (p : Row D₀) :
    (((atCopy I f C n normal i (some (p.transcript,p.control))).run p.state).map (restoreMask D₀ p.memory)) =
      HeavyCutLaw.toMask I f C n normal ops init base (W := W) component i (some p) := by
  rw [atCopy,parentMask_law,HeavyCutLaw.toMask]
  have source : restore D₀ p.memory (some (p.transcript,p.control),p.state) = some p := by
    cases p
    rfl
  rw [source]
  apply congrArg (PMF.bind _)
  funext row
  cases row <;> rfl

theorem terminal_eq {X : Type} [Fintype X] (abort : X)
    (terminal : Transcript → Message → C.Control → Instrument X C.memory) (p : Row D₀) :
    let P := withTerminal abort terminal (atCopy I f C n normal i (some (p.transcript,p.control)))
    (Quantum.law P.instrument p.state).map P.report =
      (HeavyCutLaw.toMask I f C n normal ops init base (W := W) component i (some p)).bind fun out =>
        out.elim (PMF.pure abort) (fun m => Quantum.law (terminal m.transcript m.packet m.control) m.state) := by
  dsimp only
  rw [← Program.run_labels,withTerminal_law D₀ abort terminal _ _ p.memory,
    toMask_eq I f C n normal ops init base component i p]

end Selected

end
end OwfCommit.HeavyParentInstrument
