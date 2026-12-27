import OwfCommit.Extraction.SelectedSourceIH
import OwfCommit.Recording.HeavySources.ParentInstrument
import OwfCommit.Quantum.PurifiedReadoutLaw
import OwfCommit.Extraction.CHV.OperationalPooledCHV

/-! A finite history instrument for the native prefix before the selected
source IH. The sender actions and the recording actions supply its Kraus
operators, while classical routing retains the complete private history. -/
namespace OwfCommit.CHVSourceInput

open ClassicalInteraction NativeSenderOpening ProverInstruments PrivateStopping
open TwoPhaseCommitment KeyInjection HeavyParentInstrument PrefixExecution
open scoped Classical ComplexOrder ENNReal InnerProductSpace Kronecker
noncomputable section
set_option quotPrecheck false

section Compile

variable {C : Circuit} (D : Recording C)

/-- Data read from the finite history label without measuring the sender. -/
abbrev RowData := Transcript × C.Control × D.Memory
private abbrev Sent := Message × C.Control × D.Memory

def restore (r : Option (RowData D) × State C.memory) : Option (Row D) :=
  r.1.map fun (t,c,m) => ⟨t,c,r.2,m⟩

private def sent (r : Option (Sent D) × State C.memory) : Option (Emission D) :=
  r.1.map fun (m,c,saved) => ⟨m,c,r.2,saved⟩

private def reportMap {X Y : Type} {m : ℕ} (P : Program X m) (f : X → Y) : Program Y m :=
  { P with report := f ∘ P.report }

private theorem run_reportMap {X Y Z : Type} {m : ℕ} (P : Program X m) (f : X → Y)
    (ρ : State m) (out : Y × State m → Z) :
    ((reportMap P f).run ρ).map out = (P.run ρ).map (fun p => out (f p.1,p.2)) := by
  simp only [reportMap,Program.run,PMF.map_comp,Function.comp_def]
  rfl

private theorem run_continue {X Y Z : Type} {m : ℕ} (P : Program X m)
    (next : X → Program Y m) (ρ : State m) (out : Y × State m → Z) :
    ((P.continueWith next).run ρ).map out =
      (P.run ρ).bind (fun p => ((next p.1).run p.2).map out) := by
  rw [Program.run_continueWith, PMF.map_bind]

private def emitBeforeProgram (j : ℕ) (p : RowData D) : Program (Option (Sent D)) C.memory :=
  (Program.send (D.capture j p.1 p.2.1 p.2.2)).continueWith fun out =>
    match out with
    | none => Program.pure none C.memory
    | some (_,saved) => reportMap (Program.send (C.send j p.1 p.2.1))
        (Option.map fun (m,c) => (m,c,saved))

private theorem run_emitBefore (j : ℕ) (p : RowData D) (ρ : State C.memory) :
    ((emitBeforeProgram D j p).run ρ).map (sent D) =
      emitBefore D j ⟨p.1,p.2.1,ρ,p.2.2⟩ := by
  rw [emitBeforeProgram, run_continue, emitBefore, ← Program.run_send, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext z
  rcases z with ⟨_ | ⟨w,saved⟩,σ⟩
  · simp [PMF.pure_map, sent]
  · rw [run_reportMap]
    change _ = ((C.send j p.1 p.2.1).run σ).map _
    rw [← Program.run_send, PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext a
    rcases a with ⟨_ | ⟨_,_⟩,_⟩ <;> rfl

private def postProgram (j : ℕ) (t : Transcript)
    (op : ℕ → Transcript → Message → C.Control → D.Memory → Action D.Memory C.memory) :
    Option (Sent D) → Program (Option (Sent D)) C.memory
  | none => Program.pure none C.memory
  | some (m,c,saved) => reportMap (Program.send (op j t m c saved))
      (Option.map fun (_,saved') => (m,c,saved'))

private theorem run_post (j : ℕ) (p : RowData D)
    (op : ℕ → Transcript → Message → C.Control → D.Memory → Action D.Memory C.memory)
    (z : Option (Sent D)) (σ ρ : State C.memory) :
    ((postProgram D j p.1 op z).run σ).map (sent D) =
      afterEmission D j ⟨p.1,p.2.1,ρ,p.2.2⟩ op (sent D (z,σ)) := by
  cases z with
  | none => simp [postProgram, afterEmission, sent, PMF.pure_map]
  | some z =>
    obtain ⟨m,c,saved⟩ := z
    rw [postProgram, run_reportMap]
    change _ = ((op j p.1 m c saved).run σ).map _
    rw [← Program.run_send, PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext a
    rcases a with ⟨_ | ⟨_,_⟩,_⟩ <;> rfl

private def emitProgram (j : ℕ) (p : RowData D) : Program (Option (Sent D)) C.memory :=
  match D.postSend with
  | none => emitBeforeProgram D j p
  | some op => (emitBeforeProgram D j p).continueWith (postProgram D j p.1 op)

private theorem run_emit (j : ℕ) (p : RowData D) (ρ : State C.memory) :
    ((emitProgram D j p).run ρ).map (sent D) = emit D j ⟨p.1,p.2.1,ρ,p.2.2⟩ := by
  cases tag : D.postSend with
  | none => simpa only [emit,emitProgram,tag] using run_emitBefore D j p ρ
  | some op =>
    rw [emit,emitProgram,tag,run_continue]
    change _ = (emitBefore D j ⟨p.1,p.2.1,ρ,p.2.2⟩).bind _
    rw [← run_emitBefore, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun z => run_post D j p op z.1 z.2 ρ)

variable (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (choose : Predicate D A n)
  (tape : Tape A n) (active : Active A n)

private def reply (j : ℕ) (p : RowData D) : Option (Sent D) → Option (RowData D)
  | none => none
  | some (m,c,saved) =>
    let r := wire A n R tape p.1 m
    let next := p.1 ++ [(m,r)]
    if R.valid n next && gate D A n choose j p.1 ⟨m,c,C.initial,saved⟩ r active then
      some (next,c,saved) else none

private theorem restore_reply (j : ℕ) (p : RowData D) (o : Option (Sent D))
    (ρ σ : State C.memory) :
    restore D (reply D A n R choose tape active j p o,σ) =
      keep D (next D A n R choose tape j ⟨p.1,p.2.1,ρ,p.2.2⟩ (sent D (o,σ)) active) := by
  cases o with
  | none => rfl
  | some o =>
    obtain ⟨m,c,saved⟩ := o
    let r := wire A n R tape p.1 m
    have same : gate D A n choose j p.1 ⟨m,c,C.initial,saved⟩ r active =
        gate D A n choose j p.1 ⟨m,c,σ,saved⟩ r active := rfl
    by_cases test : R.valid n (p.1 ++ [(m,r)]) = true
    · simp only [reply, restore, next, sent, Option.map_some, answer, r, test, Bool.true_and, ite_true, keep]
      rw [← same]
      split <;> rfl
    · simp [reply,restore,next,sent,answer,r,test,keep]

private def advance (j : ℕ) : Option (RowData D) → Program (Option (RowData D)) C.memory
  | none => Program.pure none C.memory
  | some p => reportMap (emitProgram D j p) (reply D A n R choose tape active j p)

private theorem run_advance (j : ℕ) (p : Option (RowData D)) (ρ : State C.memory) :
    ((advance D A n R choose tape active j p).run ρ).map (restore D) =
      (pruned D A n R choose tape active).advance j (restore D (p,ρ)) := by
  cases p with
  | none => simp [advance,restore,Process.advance,PMF.pure_map]
  | some p =>
    rw [advance, run_reportMap]
    simp only [restore, Option.map_some, Process.advance, pruned]
    rw [← run_emit, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun (o,σ) => restore_reply D A n R choose tape active j p o ρ σ)

/-- Compile a tape-fixed prefix, including the actual source/terminal recorder
actions, sender packets, and the branch guard. -/
def fixed : ℕ → Program (Option (RowData D)) C.memory
  | 0 => Program.pure (some ([],C.control,D.initial)) C.memory
  | j+1 => (fixed j).continueWith (advance D A n R choose tape active j)

theorem run_fixed (j : ℕ) :
    ((fixed D A n R choose tape active j).run C.initial).map (restore D) =
      (pruned D A n R choose tape active).run j := by
  induction j with
  | zero => simp [fixed, Process.run, pruned, first, restore, PMF.pure_map]
  | succ j ih =>
    rw [fixed, run_continue, Process.run, ← ih, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun (p,ρ) => run_advance D A n R choose tape active j p ρ)

end Compile

section Coherent

open Matrix RewindCircuit SourceRootReadout PurifiedReadoutLaw
open scoped MatrixOrder
open private OwfCommit.RewindCircuit.vectorize OwfCommit.RewindCircuit.unvectorize
  OwfCommit.RewindCircuit.vecIndex from OwfCommit.Simulation.RewindCircuit

variable {X : Type} {m : ℕ} (P : Program X m)

abbrev dimension (P : Program X m) (r : ℕ) := (m * InstrumentDilation.workspace P.instrument) * r

/-- The sender and its reference are tensored with the native coherent
history recording. This is the initialized column of the prefix unitary. -/
def coherent {r : ℕ} (ψ : OpeningSpace (m*r)) : OpeningSpace (dimension P r) :=
  clm (extend r (InstrumentDilation.embed P.instrument)) ψ

theorem coherent_norm {r : ℕ} (ψ : OpeningSpace (m*r)) : ‖coherent P ψ‖ = ‖ψ‖ := by
  let L := clm (extend r (InstrumentDilation.embed P.instrument))
  change ‖L ψ‖ = ‖ψ‖
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self L).2 _ ψ
  dsimp only [L]
  rw [← clm_adjoint, ← clm_mul, ← extend_adjoint, ← extend_mul,
    InstrumentDilation.embed_isometry, extend_one, clm_one]

/-- Purify the original state only. Every subsequent path amplitude comes
from a product of the actual instrument Kraus matrices. -/
def initial (ρ : State m) : OpeningSpace (dimension P m) :=
  coherent P (RewindCircuit.purify ρ.density ρ.positive)

theorem initial_unit (ρ : State m) : ‖initial P ρ‖ = 1 := by
  rw [initial,coherent_norm,RewindCircuit.purify_norm _ _ ρ.normalized]

private theorem extended_entry {d e r : ℕ} (J : Rect d e)
    (ψ : OpeningSpace (d*r)) (p : Fin e × Fin r) :
    (clm (extend r J) ψ) (finProdFinEquiv p) =
      ((J ⊗ₖ (1 : Operator r)) *ᵥ fun q => ψ (finProdFinEquiv q)) p := by
  change (∑ j : Fin (d*r), (extend r J) (finProdFinEquiv p) j * ψ j) = _
  rw [← (finProdFinEquiv : Fin d × Fin r ≃ Fin (d*r)).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  simp only [extend, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem coherent_density {r : ℕ} (ψ : OpeningSpace (m*r)) :
    pureDensity (coherent P ψ) = InstrumentDilation.apply P.instrument (pureDensity ψ) := by
  let K := InstrumentDilation.embed P.instrument ⊗ₖ (1 : Operator r)
  let v : Fin m × Fin r → ℂ := fun q => ψ (finProdFinEquiv q)
  have eq : (fun p => (coherent P ψ) (finProdFinEquiv p)) = K *ᵥ v :=
    funext (extended_entry (InstrumentDilation.embed P.instrument) ψ)
  change vecMulVec _ (star _) = K * vecMulVec v (star v) * Kᴴ
  rw [eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

/-- Reading one history and erasing only its private Kraus index keeps the
entire joint branch matrix, including its reference off-diagonal entries. -/
theorem recover_coherent {r : ℕ} (ψ : OpeningSpace (m*r)) (o : P.Path) :
    InstrumentDilation.recover P.instrument o (pureDensity (coherent P ψ)) =
      P.instrument.branch o (pureDensity ψ) := by
  rw [coherent_density, InstrumentDilation.recover_apply]

theorem recover_joint {r : ℕ} (ρ : JointOperator m r) (o : P.Path) :
    InstrumentDilation.recover P.instrument o (InstrumentDilation.apply P.instrument ρ) =
      P.instrument.branch o ρ := InstrumentDilation.recover_apply _ _ _

private theorem purify_density (ρ : State m) :
    densityOf (RewindCircuit.purify ρ.density ρ.positive) = ρ.density := by
  have eq : OwfCommit.RewindCircuit.unvectorize
      (OwfCommit.RewindCircuit.vectorize (CFC.sqrt ρ.density)) = CFC.sqrt ρ.density := by
    ext i j : 1
    simp only [OwfCommit.RewindCircuit.unvectorize,OwfCommit.RewindCircuit.vectorize,WithLp.ofLp_toLp,
      Function.comp_apply,Equiv.apply_symm_apply, Matrix.vec]
  change OwfCommit.RewindCircuit.unvectorize (OwfCommit.RewindCircuit.vectorize (CFC.sqrt ρ.density)) *
    (OwfCommit.RewindCircuit.unvectorize (OwfCommit.RewindCircuit.vectorize (CFC.sqrt ρ.density)))ᴴ = ρ.density
  rw [eq]
  exact RewindCircuit.sqrt_factor ρ.density ρ.positive

theorem recover_initial (ρ : State m) (o : P.Path) :
    let ψ := RewindCircuit.purify ρ.density ρ.positive
    InstrumentDilation.recover P.instrument o (pureDensity (initial P ρ)) =
      P.instrument.branch o (pureDensity ψ) :=
  recover_coherent P _ o

/-- The reduced initial register of the coherent program is the original
native sender state, including when that state is mixed. -/
theorem input_density (ρ : State m) :
    reduced (pureDensity (RewindCircuit.purify ρ.density ρ.positive)) = ρ.density :=
  (reduced_pureDensity _).trans (purify_density ρ)

private theorem reduced_branch {Y : Type} [Fintype Y] {r : ℕ} (I : Instrument Y m) (o : Y)
    (ρ : JointOperator m r) : reduced (I.branch o ρ) = branchOperator I o (reduced ρ) := by
  have add (B : Fin (I.rank o) → JointOperator m r) : reduced (∑ k, B k) = ∑ k, reduced (B k) := by
    ext a b : 1
    simp only [reduced,Matrix.sum_apply,Matrix.submatrix_apply]
    exact Finset.sum_comm
  rw [Instrument.branch,add]
  exact Finset.sum_congr rfl (fun k _ => reduced_initialize (I.kraus o k) ρ)

/-- Tracing the purifying reference from a measured history gives the
actual unnormalized sender posterior, with no renormalization of aborts. -/
theorem recover_initial_weighted (ρ : State m) (o : P.Path) :
    reduced (InstrumentDilation.recover P.instrument o (pureDensity (initial P ρ))) =
      (SourceStopExecution.Quantum.law P.instrument ρ o).toReal •
        (SourceStopExecution.Quantum.posterior P.instrument ρ o).density := by
  rw [recover_initial,reduced_branch,input_density,SourceStopExecution.Quantum.posterior_weight]
  rfl

/-- The Born law of measurement on the prepared physical history. -/
def preparedLaw (ρ : State m) : PMF P.Path :=
  pureLaw P.instrument (RewindCircuit.purify ρ.density ρ.positive)
    (RewindCircuit.purify_norm _ _ ρ.normalized)

theorem preparedLaw_atom (ρ : State m) (o : P.Path) :
    preparedLaw P ρ o = ENNReal.ofReal
      (InstrumentDilation.recover P.instrument o (pureDensity (initial P ρ))).trace.re := by
  rw [recover_initial]
  simp only [preparedLaw,pureLaw,law,PMF.ofFintype_apply]

theorem preparedLaw_eq (ρ : State m) :
    preparedLaw P ρ = SourceStopExecution.Quantum.law P.instrument ρ := by
  ext o
  rw [preparedLaw_atom, recover_initial, SourceStopExecution.Quantum.law_apply]
  rw [← reduced_trace, reduced_branch, input_density]
  rfl

theorem prepared_posterior (ρ : State m) (o : P.Path) (live : o ∈ (preparedLaw P ρ).support) :
    (preparedLaw P ρ o).toReal⁻¹ •
      reduced (InstrumentDilation.recover P.instrument o (pureDensity (initial P ρ))) =
        (SourceStopExecution.Quantum.posterior P.instrument ρ o).density := by
  have nw : (preparedLaw P ρ o).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp live) (PMF.apply_ne_top _ _)).ne'
  rw [recover_initial_weighted, ← preparedLaw_eq, smul_smul, inv_mul_cancel₀ nw, one_smul]

/-- Report the measured classical history and the normalized reduced
posterior on its support. Zero-weight histories may use any posterior. -/
def preparedRead (ρ : State m) : PMF (X × State m) :=
  (preparedLaw P ρ).map (fun o => (P.report o,SourceStopExecution.Quantum.posterior P.instrument ρ o))

theorem preparedRead_run (ρ : State m) : preparedRead P ρ = P.run ρ := by
  rw [preparedRead,preparedLaw_eq]
  simp only [Program.run,PreKeyInstrument.measured,PMF.map_comp,Function.comp_def]

end Coherent

section Native

open PublicHashKey NativeCoverage RecorderInstrument NativeTape.Reader
open FreshParent (EarlierCases tape blankParents)
open SelectedSourceIH (copyStart)

open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.ParentCountingLaw.choose from OwfCommit.Binding.SecondPhase.ParentCountingLaw
open private OwfCommit.SelectedSourceIH.freshJobs_abort from OwfCommit.Extraction.SelectedSourceIH

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
  (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
  {W T sites padded estimates seeds indices range : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Copy := Fin ((ProtocolGrid.schedule I.wire f).copies.count n)
private abbrev Raw := RawSource.Raw T padded estimates seeds indices range

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices range (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates)
    (seeds := seeds) (indices := indices) (range := range))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (range := range) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n + 1)) (i : Copy I f n)

local notation "S₀" => (ProtocolGrid.schedule I.wire f)
local notation "R₀" => (ExchangeGrammar.rule I.wire f)
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f C n normal ops init base (W := W) component)
local notation "begin₀" => (copyStart I.wire f n i)
local notation "choose₀" => (OwfCommit.ParentCountingLaw.choose I f C n normal
  (physicalOps I f C n ops) (rawInit I f n init (sites := sites)) (rawBase I f C n base (sites := sites))
  (W := W) component)

private def earlierProgram : Program (Option (RowData D₀)) C.memory :=
  (Program.draw (PMF.uniformOfFintype (EarlierCases I.wire f n i)) C.memory).continueWith fun coin =>
    fixed D₀ S₀ n R₀ choose₀
      (tape I.wire f n normal i ((fun _ => false),coin) (blankParents I.wire f n normal i))
      (componentActive S₀ n component) begin₀

private theorem run_earlier :
    ((earlierProgram I f C n normal ops init base component i (W := W)).run C.initial).map (restore D₀) =
      SelectedSourceIH.earlierLaw I f C n normal ops init base component i (W := W) := by
  unfold earlierProgram SelectedSourceIH.earlierLaw
  rw [run_continue, Program.run_draw, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun draws => run_fixed D₀ S₀ n R₀ choose₀ _ _ _)

private def jobsProgram (prior : Jobs) : Option (RowData D₀) → Program (Option (RowData D₀)) C.memory
  | none => Program.pure none C.memory
  | some (t,c,m) => reportMap (HeavyParentInstrument.jobs (C := C) R₀ n prior begin₀ (some (t,c)))
      (Option.map fun (t',c') => (t',c',m))

private theorem run_jobs (prior : Jobs) (p : Option (RowData D₀)) (ρ : State C.memory) :
    ((jobsProgram I f C n normal ops init base component i (W := W) prior p).run ρ).map (restore D₀) =
      ParentCountingLaw.freshJobs D₀ R₀ n prior begin₀ (restore D₀ (p,ρ)) := by
  cases p with
  | none =>
    have fail := OwfCommit.SelectedSourceIH.freshJobs_abort I f C n normal ops init base component (W := W)
      prior begin₀
    simpa [jobsProgram,restore,PMF.pure_map] using fail.symm
  | some p =>
    obtain ⟨t,c,m⟩ := p
    rw [jobsProgram,run_reportMap]
    have law := HeavyParentInstrument.jobs_law D₀ R₀ n prior begin₀ (some (t,c)) ρ m
    refine (?_ : _ = ((HeavyParentInstrument.jobs (C := C) R₀ n prior begin₀ (some (t,c))).run ρ).map
      (HeavyParentInstrument.restore D₀ m)).trans law
    apply congrArg (PMF.map · _)
    funext z
    rcases z with ⟨_ | ⟨_,_⟩,_⟩ <;> rfl

/-- The selected source has not yet received any IH challenge. The program
contains exactly the public earlier-copy coins and preceding source jobs. -/
def prepareProgram (prior : Jobs) : Program (Option (RowData D₀)) C.memory :=
  (earlierProgram I f C n normal ops init base component i (W := W)).continueWith
    (jobsProgram I f C n normal ops init base component i (W := W) prior)

/-- Measurement of the compiled histories gives the actual optional pre-IH
row, including transcript, private memory, and correlated sender posterior. -/
theorem prepare_run (prior : Jobs) :
    ((prepareProgram I f C n normal ops init base component i (W := W) prior).run C.initial).map (restore D₀) =
      SelectedSourceIH.prepare I f C n normal ops init base component i prior (W := W) := by
  unfold prepareProgram SelectedSourceIH.prepare
  rw [run_continue, ← run_earlier, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun (p,ρ) => run_jobs I f C n normal ops init base component i prior p ρ)

open NativeIHSource (Choice sampleChoice)

private instance choiceFintype (T sites padded : ℕ) : Fintype (Choice T sites padded) :=
  Fintype.ofInjective (fun c : Choice T sites padded => (c.slots,c.source,c.tape)) (by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ same
    simpa only [Prod.mk.injEq, Choice.mk.injEq] using same)

/-- Draw the native slot/source choice before the prefix. Keep a valid choice
also when the subsequent prefix aborts. An invalid draw has its own label. -/
def choosingProgram : Program (Option (Choice T sites padded × Option (RowData D₀))) C.memory :=
  (Program.draw (sampleChoice T sites padded) C.memory).continueWith fun pick =>
    match pick with
    | none => Program.pure none C.memory
    | some c => reportMap
        (prepareProgram I f C n normal ops init base component i (W := W)
          ((SelectedSourceIH.jobs I.wire f n normal i).take c.site.val))
        (fun p => some (c,p))

def restoreChoice {T sites padded : ℕ} {C : Circuit} (D : Recording C)
    (z : Option (Choice T sites padded × Option (RowData D)) × State C.memory) :
    Option (Choice T sites padded × Option (Row D)) :=
  z.1.map fun (c,p) => (c,restore D (p,z.2))

/-- The exact measure of each choice and its conditional native row.
The two sources of abort retain their original probabilities. -/
theorem choosing_run :
    ((choosingProgram I f C n normal ops init base component i (W := W)).run C.initial).map (restoreChoice D₀) =
    (sampleChoice T sites padded).bind (fun
      | none => PMF.pure none
      | some c =>
        (SelectedSourceIH.prepare I f C n normal ops init base component i
          ((SelectedSourceIH.jobs I.wire f n normal i).take c.site.val) (W := W)).map
          (fun p => some (c,p))) := by
  rw [choosingProgram,run_continue,Program.run_draw,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext c
  cases c with
  | none => simp [PMF.pure_map,restoreChoice]
  | some c =>
    change ((reportMap _ _).run C.initial).map (restoreChoice D₀) = _
    rw [run_reportMap]
    change _ = (SelectedSourceIH.prepare I f C n normal ops init base component i
      ((SelectedSourceIH.jobs I.wire f n normal i).take c.site.val) (W := W)).map
      (fun p => some (c,p))
    rw [← prepare_run, PMF.map_comp]
    rfl

end Native

section Operational

open PublicHashKey RewindCircuit OperationalPooledCHV
open NativeIHSource (Choice)
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.OperationalPooledCHV.copyAt from OwfCommit.Extraction.CHV.OperationalPooledCHV

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k b : ℕ}
  (X : Native I f n normal sign k b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))

local notation "Q" => X.recorder
local notation "i" => (OwfCommit.OperationalPooledCHV.copyAt I f n c j)
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f (Q).circuit n normal
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)

/-- Prefix for the actual scheduled physical copy, with its choice and all
native earlier events retained. No challenge label is an input. -/
abbrev selectedProgram :=
  choosingProgram I f (Q).circuit n normal (Q).ops (Q).initial (Q).base c i (W := (Q).W)

/-- Public dimension of the CHV input including its native history and
purifying reference. -/
abbrev selectedDimension := dimension (selectedProgram X c j) (Q).circuit.memory

/-- One normalized input for the selected copy. The context can be attached
classically without changing this vector or selecting any target bits. -/
def selectedInitial : OpeningSpace (selectedDimension X c j) :=
  initial (selectedProgram X c j) (Q).circuit.initial

theorem selectedInitial_unit : ‖selectedInitial X c j‖ = 1 :=
  initial_unit (selectedProgram X c j) (Q).circuit.initial

variable {contexts : ℕ} (context : PMF (Fin contexts)) (θ : Fin contexts)

private def drawRow (z : Option (Choice (Q).T (ProtectedMiss.sitesAt I f n) (Q).padded ×
    Option (Row D₀))) : Option ((Fin contexts × Choice (Q).T (ProtectedMiss.sitesAt I f n) (Q).padded) × Row D₀) :=
  z.bind fun (choice,row) => row.map fun p => ((θ,choice),p)

/-- Measuring the native retained preparation presents exactly the
external CHV sender's original pre-IH law on this fixed context. -/
theorem selected_run :
    (((selectedProgram X c j).run (Q).circuit.initial).map (restoreChoice D₀)).map (drawRow X c θ) =
      (OperationalPooledCHV.program X c j context).beforeIHAt θ := by
  rw [choosing_run, NativeIHSource.Program.beforeIHAt,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext choice
  cases choice with
  | none => simp only [drawRow,PMF.pure_map]; rfl
  | some choice =>
    change _ = ((OperationalPooledCHV.program X c j context).prepare θ choice).map
      (Option.map fun row => ((θ,choice),row))
    rw [PMF.map_comp]
    apply congrArg (fun report => ((OperationalPooledCHV.program X c j context).prepare θ choice).map report)
    funext row
    cases row <;> rfl

/-- Read the actual pure source input before giving the sender its uniform
target. Both the classical row and its sender marginal agree jointly. -/
theorem selected_measured_run :
    ((preparedRead (selectedProgram X c j) (Q).circuit.initial).map (restoreChoice D₀)).map (drawRow X c θ) =
      (OperationalPooledCHV.program X c j context).beforeIHAt θ := by
  rw [preparedRead_run]
  exact selected_run X c j context θ

/-- Failure mass includes invalid padded choices and native prefix aborts. -/
theorem selected_abort :
    (((preparedRead (selectedProgram X c j) (Q).circuit.initial).map (restoreChoice D₀)).map (drawRow X c θ)) none =
      (OperationalPooledCHV.program X c j context).beforeIHAt θ none :=
  congrArg (fun μ => μ none) (selected_measured_run X c j context θ)

/-- Independently drawing the uniform target before or after the prepared
record has the same full joint law, with its original abort probability. -/
theorem selected_target_independent {Y : Type} (target : PMF Y) :
    let μ := ((preparedRead (selectedProgram X c j) (Q).circuit.initial).map (restoreChoice D₀)).map (drawRow X c θ)
    μ.bind (fun p => target.map (p, ·)) = target.bind (fun v => μ.map (·,v)) :=
  PMF.bind_comm _ _ _

end Operational

end
end OwfCommit.CHVSourceInput
