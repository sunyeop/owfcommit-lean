import OwfCommit.Recording.HeavySources.WorkspaceSender
import OwfCommit.Recording.HeavySources.Preparation
import OwfCommit.Recording.HeavySources.RetainedRead

/-! The guarded continuation on a retained register projects to the same
native public execution on the sender's reduced state. -/
namespace OwfCommit.HeavyWorkspaceContinuation

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments SourceRootReadout
open PrivateStopping HeavyWorkspaceSender PreKeyInstrument SourceStopExecution
open NativeTape.Reader InteractiveHashing
open scoped Classical ENNReal
noncomputable section

section Measurements

variable {d w : ℕ} (extra : Layout d w) {Y : Type} [Fintype Y] (I : Instrument Y d)

/-- A lifted instrument has the same label probabilities on the reduced
sender's memory, also when the retained register is entangled with it. -/
theorem law_lift (ρ : State extra.dim) :
    Quantum.law (instrument extra I) ρ = Quantum.law I (extra.reducedState ρ) := by
  ext y
  rw [Quantum.law_apply,Quantum.law_apply]
  change ENNReal.ofReal (branchOperator (instrument extra I) y ρ.density).trace.re =
    ENNReal.ofReal (branchOperator I y (extra.reduce ρ.density)).trace.re
  rw [← extra.reduce_trace (branchOperator (instrument extra I) y ρ.density),reduce_branch]

open private OwfCommit.HeavyWorkspaceSender.density_injective from OwfCommit.Recording.HeavySources.WorkspaceSender

theorem posterior_lift (ρ : State extra.dim) (y : Y) (seen : y ∈ (Quantum.law (instrument extra I) ρ).support) :
    extra.reducedState (Quantum.posterior (instrument extra I) ρ y) =
      Quantum.posterior I (extra.reducedState ρ) y := by
  have big := Quantum.posterior_weight (instrument extra I) ρ y
  have small := Quantum.posterior_weight I (extra.reducedState ρ) y
  let w := (Quantum.law (instrument extra I) ρ y).toReal
  have nz : w ≠ 0 := (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp seen) (PMF.apply_ne_top _ _)).ne'
  have eq := congrArg extra.reduce big
  change extra.reduce (w • (Quantum.posterior (instrument extra I) ρ y).density) =
    extra.reduce (branchOperator (instrument extra I) y ρ.density) at eq
  rw [Layout.reduce_smul,reduce_branch] at eq
  rw [← law_lift extra I ρ] at small
  apply OwfCommit.HeavyWorkspaceSender.density_injective
  have scaled : w • (extra.reducedState (Quantum.posterior (instrument extra I) ρ y)).density =
      w • (Quantum.posterior I (extra.reducedState ρ) y).density := eq.trans small.symm
  simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using
    congrArg (fun M : Operator d => w⁻¹ • M) scaled

/-- Retain the same measured label and project the corresponding posterior. -/
theorem measured_lift (ρ : State extra.dim) :
    (measured (instrument extra I) ρ).map (fun p => (p.1,extra.reducedState p.2)) =
      measured I (extra.reducedState ρ) := by
  let μ := Quantum.law (instrument extra I) ρ
  unfold measured
  rw [PMF.map_comp,← law_lift extra I ρ]
  unfold PMF.map
  rw [← PMF.bindOnSupport_eq_bind μ,← PMF.bindOnSupport_eq_bind μ]
  apply congrArg (PMF.bindOnSupport μ)
  funext y seen
  simp only [Function.comp_apply,posterior_lift extra I ρ y seen]

end Measurements

section Parents

variable (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w) (blank : Fin w)

local notation "C₊" => (circuit C memory opening blank)

variable (DL : Recording (circuit C memory opening blank)) (D : Recording C) (saved : DL.Memory → D.Memory)

/-- Partial-trace only the sender memory. The public data and private
classical log travel with the same measured branch. -/
def reduceRow (p : Row DL) : Row D :=
  ⟨p.transcript,p.control,memory.reducedState p.state,saved p.memory⟩

def reduceMask (p : PostMaskCut.Masked C₊ DL.Memory) : PostMaskCut.Masked C D.Memory :=
  ⟨p.transcript,p.packet,p.control,memory.reducedState p.state,saved p.memory⟩

private theorem commuting_bind {X X' Y Y' : Type} (μ : PMF X) (projectX : X → X') (projectY : Y → Y')
    (A : X → PMF Y) (B : X' → PMF Y') (same : ∀ x, (A x).map projectY = B (projectX x)) :
    (μ.bind A).map projectY = (μ.map projectX).bind B := by
  rw [PMF.map_bind,PMF.bind_map]
  exact congrArg (PMF.bind μ) (funext same)

variable (R : PublicStop.Rule) (n : ℕ)
local notation "project" => (Option.map (OwfCommit.HeavyWorkspaceContinuation.reduceRow C memory opening blank DL D saved))
local notation "maskProject" => (Option.map (OwfCommit.HeavyWorkspaceContinuation.reduceMask C memory opening blank DL D saved))

set_option backward.isDefEq.respectTransparency false in
theorem step_map (j : ℕ) (word : Message) (p : Option (Row DL)) :
    (ParentCountingLaw.step DL R n j word p).map project =
      ParentCountingLaw.step D R n j word (project p) := by
  rcases p with _ | p
  · simp [ParentCountingLaw.step,PMF.pure_map]
  · let A := C.send j p.transcript p.control
    simp only [Option.map_some,reduceRow,ParentCountingLaw.step]
    have sendEq : C₊.send j p.transcript p.control = action memory A := rfl
    rw [sendEq,← action_run memory A p.state]
    simp only [PMF.map_comp]
    apply congrArg (fun k => ((action memory A).run p.state).map k)
    funext outcome
    rcases outcome with _ | ⟨m,c,s⟩
    · rfl
    · let t := p.transcript ++ [(m,if R.valid n p.transcript && R.senderOK n p.transcript m then word else [])]
      change project (if R.valid n t then some ⟨t,c,s,p.memory⟩ else none) =
        if R.valid n t then some ⟨t,c,memory.reducedState s,saved p.memory⟩ else none
      by_cases reached : R.valid n t = true
      · rw [ite_eq_left reached,ite_eq_left reached]
        rfl
      · rw [ite_eq_right reached,ite_eq_right reached]
        rfl

theorem freshRows_map (m k pos j : ℕ) (p : Option (Row DL)) :
    (ParentCountingLaw.freshRows DL R n m k pos j p).map project =
      ParentCountingLaw.freshRows D R n m k pos j (project p) := by
  induction m generalizing pos j p with
  | zero => simp [ParentCountingLaw.freshRows,PMF.pure_map]
  | succ m ih =>
    simp only [ParentCountingLaw.freshRows,PMF.map_bind]
    apply congrArg (PMF.bind (PMF.uniformOfFintype (Bits (k+m))))
    funext coin
    rw [← step_map C memory opening blank DL D saved R n j (encodeRow pos coin) p,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext q
    simp only [Function.comp_apply]
    rw [← step_map C memory opening blank DL D saved R n (j+1) [] q,PMF.bind_map]
    exact congrArg (PMF.bind _) (funext (ih (pos+1) (j+2)))

/-- Every actual triangular parent job commutes with the reduced-state
projection. Future challenge rows are sampled at the same exchanges. -/
theorem freshJobs_map (work : Jobs) (j : ℕ) (p : Option (Row DL)) :
    (ParentCountingLaw.freshJobs DL R n work j p).map project =
      ParentCountingLaw.freshJobs D R n work j (project p) := by
  induction work generalizing j p with
  | nil => simp [ParentCountingLaw.freshJobs,PMF.pure_map]
  | cons job work ih =>
    rcases job with ⟨id,N⟩
    rw [ParentCountingLaw.freshJobs,ParentCountingLaw.freshJobs,
      commuting_bind _ project project _ _ (ih (j+N.rounds)),freshRows_map C memory opening blank DL D saved R n]

def mask (j : ℕ) (p : Option (Row D)) : PMF (Option (PostMaskCut.Masked C D.Memory)) :=
  p.elim (PMF.pure none) (fun p => PostMaskCut.sendMask j p.transcript (p.control,p.state) p.memory)

theorem mask_map (j : ℕ) (p : Option (Row DL)) :
    (mask C₊ DL j p).map maskProject = mask C D j (project p) := by
  rcases p with _ | p
  · simp [mask,PMF.pure_map]
  · let A := C.send j p.transcript p.control
    let emit₁ : Option (Message × (C.Control × State memory.dim)) → Option (PostMaskCut.Masked C₊ DL.Memory) :=
      Option.map fun (m,c,s) => ⟨p.transcript,m,c,s,p.memory⟩
    let emit₀ : Option (Message × (C.Control × State C.memory)) → Option (PostMaskCut.Masked C D.Memory) :=
      Option.map fun (m,c,s) => ⟨p.transcript,m,c,s,saved p.memory⟩
    change (((action memory A).run p.state).map emit₁).map maskProject =
      (A.run (memory.reducedState p.state)).map emit₀
    rw [← action_run memory A p.state]
    simp only [PMF.map_comp]
    apply congrArg (fun k => ((action memory A).run p.state).map k)
    funext out
    rcases out with _ | ⟨m,c,s⟩ <;> rfl

/-- From a source-cut row, finish the physical parent interval and emit
its mask before the verifier's key. -/
def parentMask (work : Jobs) (start cut : ℕ) (p : Option (Row D)) : PMF (Option (PostMaskCut.Masked C D.Memory)) :=
  (ParentCountingLaw.freshJobs D R n work start p).bind (mask C D cut)

theorem parentMask_map (work : Jobs) (start cut : ℕ) (p : Option (Row DL)) :
    (parentMask C₊ DL R n work start cut p).map maskProject =
      parentMask C D R n work start cut (project p) := by
  rw [parentMask,parentMask,commuting_bind _ project maskProject _ _ (mask_map C memory opening blank DL D saved cut),
    freshJobs_map C memory opening blank DL D saved R n]

/-- Run the lifted terminal instrument on the physical post-mask
posterior, keeping any aborted prefix as its ordinary outcome. -/
def finishLifted {Y : Type} [Fintype Y] (abort : Y)
    (T : Transcript → Message → C.Control → Instrument Y C.memory)
    (work : Jobs) (start cut : ℕ) (p : Option (Row DL)) : PMF Y :=
  (parentMask C₊ DL R n work start cut p).bind fun out => out.elim (PMF.pure abort) (fun m =>
    Quantum.law (instrument memory (T m.transcript m.packet m.control)) m.state)

theorem finishLifted_eq {Y : Type} [Fintype Y] (abort : Y)
    (T : Transcript → Message → C.Control → Instrument Y C.memory)
    (work : Jobs) (start cut : ℕ) (p : Option (Row DL)) :
    finishLifted C memory opening blank DL R n abort T work start cut p =
      (parentMask C D R n work start cut (project p)).bind fun out => out.elim (PMF.pure abort) (fun m =>
        Quantum.law (T m.transcript m.packet m.control) m.state) := by
  rw [finishLifted,← parentMask_map C memory opening blank DL D saved R n,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with _ | m
  · rfl
  · exact law_lift memory (T m.transcript m.packet m.control) m.state

end Parents

section Native

open PublicHashKey RecorderInstrument
open private OwfCommit.HeavyCutLaw.recording from OwfCommit.Recording.HeavySources.CutLaw
open private OwfCommit.HeavyPreparation.atMask from OwfCommit.Recording.HeavySources.Preparation

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d) (C : Circuit) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : InstrumentReflection.Implementation C) (negate : Bool)
  (blankData : Fin C.memory) (W : ℕ) [NeZero W]
  {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w) (blank : Fin w)
  (DL : Recording (circuit C memory opening blank))

variable {T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
private abbrev Raw := RawSource.Raw T padded estimates seeds indices fingerprints
variable (ops : Copy I f n → Transcript → C.Control →
    Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))

local notation "observer" => (fun i t m c (_ : Raw (T := T) (padded := padded) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) => factory i t m c)
local notation "D₀" => (OwfCommit.HeavyCutLaw.recording I f C n normal ops init observer (W := W))
local notation "nativeWork" => (ParentJobCoins.jobs I.wire f n normal)
local notation "source" => (FreshParent.sourceCut I.wire f n normal)
local notation "maskClock" => (PreKeyExecution.boundary (A I f) n)
local notation "R₀" => (ExchangeGrammar.rule I.wire f)

private theorem toMask_eq (c : Comp I f n) (i : Copy I f n) (p : Option (Row (D₀ c))) :
    parentMask C (D₀ c) R₀ n (nativeWork i) (source i) (maskClock i) p =
      HeavyCutLaw.toMask I f C n normal ops init observer c i p (W := W) := by
  rw [parentMask,HeavyCutLaw.toMask]
  apply congrArg (PMF.bind _)
  funext m
  cases m <;> rfl

/-- The actual lifted parent interval followed by the native stopped
root and reflected trial has the full guarded joint opening law. -/
theorem native_finish (c : Comp I f n) (i : Copy I f n) (save : DL.Memory → (D₀ c).Memory) (p : Row DL) :
    finishLifted C memory opening blank DL R₀ n none
      (OwfCommit.HeavyPreparation.atMask I f C n normal factory positive L negate blankData W i)
      (nativeWork i) (source i) (maskClock i) (some p) =
      (HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (W := W)
        (some (reduceRow C memory opening blank DL (D₀ c) save p))).map
        (HeavyFreshTrial.encode I f n i normal) := by
  rw [finishLifted_eq C memory opening blank DL (D₀ c) save R₀ n]
  rw [toMask_eq I f C n normal factory W ops init]
  simp only [Option.map_some]
  rw [← HeavyParentInstrument.terminal_eq I f C n normal ops init observer c i]
  rw [← HeavyWitnessInstrument.law_readout]
  exact HeavyPreparation.instrument_law I f C n normal factory positive L negate blankData W ops init c i _

end Native

section Bank

open RetainedWorkspace
open private OwfCommit.RetainedWorkspace.layout from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.HeavyWorkspaceSender.density_injective from OwfCommit.Recording.HeavySources.WorkspaceSender
open private OwfCommit.HeavyHistoryWorkspace.dataOrder from OwfCommit.Recording.HeavySources.HistoryWorkspace

variable {X : Type} [Fintype X] {m : ℕ} (J : Instrument X m) (W r : ℕ) (i : Fin W)

private def splitWork : ((Fin W → Work J) × Fin r) ≃ (Work J × Fin (spectators J W r i)) where
  toFun p := (p.1 i,Fintype.equivFin _ ((fun j => p.1 j),p.2))
  invFun p :=
    let other := (Fintype.equivFin (Spectator J W r i)).symm p.2
    (fun j => if h : j = i then p.1 else other.1 ⟨j,h⟩,other.2)
  left_inv := by
    rintro ⟨f,u⟩
    simp only [Equiv.symm_apply_apply,Prod.mk.injEq,and_true]
    funext a
    by_cases h : a = i
    · subst a; simp
    · simp [h]
  right_inv := by
    rintro ⟨a,b⟩
    simp only [dite_true,Prod.mk.injEq,true_and]
    let e := Fintype.equivFin (Spectator J W r i)
    let other := e.symm b
    have restore : ((fun j : {j : Fin W // j ≠ i} =>
      if h : j.val = i then a else other.1 ⟨j.val,h⟩),other.2) = other := by
      apply Prod.ext
      · funext j
        exact dite_eq_right j.property
      · rfl
    change e _ = b
    rw [restore]
    exact e.apply_symm_apply b

private theorem align (a : Fin m) (s : (Fin W → Work J) × Fin r) :
    (retainedLayout J W r).coordinates.symm (a,Fintype.equivFin _ s) =
      (OwfCommit.RetainedWorkspace.layout J W r i).symm
        (finProdFinEquiv (a,(splitWork J W r i s).1),(splitWork J W r i s).2) := by
  let pack := Fintype.equivFin (Register J W r)
  have hi : (retainedLayout J W r).coordinates.symm (a,Fintype.equivFin _ s) = pack (a,s) := by
    apply (retainedLayout J W r).coordinates.injective
    rw [Equiv.apply_symm_apply]
    change _ = (Equiv.prodCongr (Equiv.refl (Fin m)) (Fintype.equivFin _)) (pack.symm (pack (a,s)))
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hi]
  apply (OwfCommit.RetainedWorkspace.layout J W r i).injective
  rw [Equiv.apply_symm_apply]
  change (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)) (split J W r i (pack.symm (pack (a,s)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The partial trace used by the enlarged sender is the same sender
marginal used by the actual retained terminal read. -/
theorem retained_sender (ρ : State (dim J W r)) :
    (retainedLayout J W r).reducedState ρ = HeavyRetainedRead.sender J W r i ρ := by
  apply OwfCommit.HeavyWorkspaceSender.density_injective
  ext a b : 1
  let μ := (OwfCommit.RetainedWorkspace.layout J W r i).symm
  let L := (retainedLayout J W r).coordinates.symm
  let term (u : Work J) (v : Fin (spectators J W r i)) := ρ.density
    (μ (finProdFinEquiv (a,u),v)) (μ (finProdFinEquiv (b,u),v))
  change (∑ s : Fin (retainedCount J W r), ρ.density (L (a,s)) (L (b,s))) = _
  simp only [HeavyRetainedRead.sender,HeavyRetainedRead.marginal,reduced,Matrix.sum_apply,Matrix.submatrix_apply]
  change (∑ s : Fin (retainedCount J W r), ρ.density (L (a,s)) (L (b,s))) = ∑ u, ∑ v, term u v
  rw [← (Fintype.equivFin ((Fin W → Work J) × Fin r)).sum_comp]
  change (∑ s : (Fin W → Work J) × Fin r, ρ.density (L (a,Fintype.equivFin _ s))
    (L (b,Fintype.equivFin _ s))) = _
  simp_rw [show ∀ (x : Fin m) s, L (x,Fintype.equivFin _ s) =
    μ (finProdFinEquiv (x,(splitWork J W r i s).1),(splitWork J W r i s).2) from align J W r i]
  change (∑ s, term (splitWork J W r i s).1 (splitWork J W r i s).2) = _
  rw [(splitWork J W r i).sum_comp (fun p => term p.1 p.2),Fintype.sum_prod_type]

end Bank

end
end OwfCommit.HeavyWorkspaceContinuation
