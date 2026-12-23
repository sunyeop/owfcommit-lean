import V19CommonPhysicalRoot

/-! A continuing source cycle checks the inner-bank support on its full
pulled-back coarse branch followed by repair. The forward simulation may
temporarily use the inner workspace. -/
namespace OwfCommit.V19CommonRootReachSource

open ClassicalInteraction Matrix ProverInstruments SourceRootReadout SourceStopExecution
open SourceStopExecution.Recorder
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ} (inside : Fin d → Prop)

/-- Both matrix indices of the state are in the designated subspace. -/
def Supported (ρ : Operator d) : Prop :=
  ∀ a b, ¬inside a ∨ ¬inside b → ρ a b = 0

/-- A Kraus operator does not map an inside basis vector outside. -/
def NoLeak (K : Operator d) : Prop :=
  ∀ a b, ¬inside a → inside b → K a b = 0

theorem sandwich {K ρ : Operator d} (keep : NoLeak inside K) (ready : Supported inside ρ) :
    Supported inside (K * ρ * Kᴴ) := by
  intro a b off
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : inside u
  · by_cases hv : inside v
    · rcases off with left | right
      · rw [keep a u left hu,zero_mul,zero_mul]
      · rw [Matrix.conjTranspose_apply,keep b v right hv,star_zero,mul_zero]
    · rw [ready u v (Or.inr hv),mul_zero,zero_mul]
  · rw [ready u v (Or.inl hu),mul_zero,zero_mul]

private theorem supported_of_smul {α : ℝ} (ha : α ≠ 0) {ρ : Operator d}
    (ready : Supported inside (α • ρ)) : Supported inside ρ := by
  intro a b off
  have h := ready a b off
  rw [Matrix.smul_apply,smul_eq_zero] at h
  exact h.resolve_left ha

private theorem support_weight {X : Type} (μ : PMF X) {x : X} (seen : x ∈ μ.support) : (μ x).toReal ≠ 0 :=
  (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp seen) (PMF.apply_ne_top _ _)).ne'

theorem posterior_supported {Y : Type} [Fintype Y] (K : Instrument Y d) (y : Y)
    (keep : ∀ k, NoLeak inside (K.kraus y k)) (ρ : State d) (ready : Supported inside ρ.density)
    (seen : y ∈ (Quantum.law K ρ).support) : Supported inside (Quantum.posterior K ρ y).density := by
  apply supported_of_smul inside (support_weight _ seen)
  rw [Quantum.posterior_weight]
  intro a b off
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ => sandwich inside (keep k) ready a b off

section Source

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

open private OwfCommit.SourceStopExecution.Quantum.projector from SourceStopExecution

/-- Pull the actual diagonal coarse record back through the actual
lookahead gate on the same workspace. -/
def pullback (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints) : Operator d :=
  let U : Operator d := R.lookahead
  Uᴴ * OwfCommit.SourceStopExecution.Quantum.projector (R.read c g) z * U

/-- Local support conditions on individual physical branches. The
coarse-read and repair factor is tested together, so no condition on the
intermediate forward state is imposed. -/
structure Local : Prop where
  estimate : ∀ e k, NoLeak inside (R.estimate.kraus e k)
  cycle : ∀ e c g z k, NoLeak inside ((R.repair e c g z).kraus true k * pullback R c g z)

private theorem recovered_density (ρ : State d) (e : Fin estimates)
    (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints) :
    ((Quantum.law (Quantum.measure (R.read c g)) (R.prepared ρ e) z).toReal : ℝ) •
        (R.repairedInput ρ e c g z).density =
      pullback R c g z * (Quantum.posterior R.estimate ρ (some e)).density * (pullback R c g z)ᴴ := by
  let U : Operator d := R.lookahead
  let P := OwfCommit.SourceStopExecution.Quantum.projector (R.read c g) z
  let before := (Quantum.posterior R.estimate ρ (some e)).density
  let after := (Quantum.posterior (Quantum.measure (R.read c g)) (R.prepared ρ e) z).density
  let a := (Quantum.law (Quantum.measure (R.read c g)) (R.prepared ρ e) z).toReal
  have coarse := Quantum.posterior_weight (Quantum.measure (R.read c g)) (R.prepared ρ e) z
  change a • after = ∑ _ : Fin 1, P * (U * before * Uᴴ) * Pᴴ at coarse
  rw [Fintype.sum_unique] at coarse
  change a • (Uᴴ * after * (Uᴴ)ᴴ) = (Uᴴ * P * U) * before * (Uᴴ * P * U)ᴴ
  rw [← Matrix.smul_mul,← Matrix.mul_smul,coarse]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

variable [Nonempty (Fin seeds)]

private theorem draw_supported (s : Memory d) (c : Fin padded) (e : Fin estimates) (g : Fin seeds)
    (z : Record indices fingerprints) (ok : Bool) (seen : some (e,g,z,ok) ∈ (R.draw s c).support) :
    s.alive = true ∧ some e ∈ (Quantum.law R.estimate s.state).support ∧
      z ∈ (Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e)).support ∧
      ok ∈ (Quantum.law (R.repair e c g z) (R.repairedInput s.state e c g z)).support := by
  by_cases alive : s.alive = true
  · simp only [Operations.draw,alive,Bool.not_true,Bool.false_eq_true,ite_false] at seen
    obtain ⟨a,est,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    cases a with
    | none => simp [PMF.support_pure] at rest
    | some e' =>
      obtain ⟨g',_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
      obtain ⟨z',record,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
      obtain ⟨ok',repair,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
      cases eq
      exact ⟨alive,est,record,repair⟩
  · have dead : s.alive = false := Bool.eq_false_iff.mpr alive
    simp [Operations.draw,dead,PMF.support_pure] at seen

/-- Every reached continuing step that remains live preserves support. -/
theorem advance_supported (locality : Local inside R) (s : Memory d) (c : Fin padded)
    (o : Outcome estimates seeds indices fingerprints) (ready : s.alive = true → Supported inside s.state.density)
    (seen : o ∈ (R.draw s c).support) :
    (R.advance s c o).alive = true → Supported inside (R.advance s c o).state.density := by
  intro cont
  rcases o with _ | ⟨e,g,z,ok⟩
  · cases cont
  · change ok = true at cont
    subst ok
    obtain ⟨alive,est,record,repair⟩ := draw_supported R s c e g z true seen
    have first := posterior_supported inside R.estimate (some e) (locality.estimate _) s.state (ready alive) est
    let a := (Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e) z).toReal
    let b := (Quantum.law (R.repair e c g z) (R.repairedInput s.state e c g z) true).toReal
    let base := (Quantum.posterior R.estimate s.state (some e)).density
    let back := pullback R c g z
    let out := (Quantum.posterior (R.repair e c g z) (R.repairedInput s.state e c g z) true).density
    change Supported inside out
    apply supported_of_smul inside (support_weight _ repair)
    apply supported_of_smul inside (support_weight _ record)
    change Supported inside (a • (b • out))
    rw [show b • out = branchOperator (R.repair e c g z) true (R.repairedInput s.state e c g z).density
      from Quantum.posterior_weight _ _ _]
    unfold branchOperator
    rw [Finset.smul_sum]
    intro x y outside
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    let K := (R.repair e c g z).kraus true k
    change (a • (K * (R.repairedInput s.state e c g z).density * Kᴴ)) x y = 0
    rw [← Matrix.smul_mul,← Matrix.mul_smul,recovered_density]
    have equal : K * (back * base * backᴴ) * Kᴴ = (K * back) * base * (K * back)ᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    change (K * (back * base * backᴴ) * Kᴴ) x y = 0
    rw [equal]
    exact sandwich inside (locality.cycle e c g z k) first x y outside

private theorem checkpoint_supported (locality : Local inside R) (T : ℕ)
    (s : Memory d) (log : Kernel.Log (padded := padded) (Outcome := Outcome estimates seeds indices fingerprints))
    (tape : Fin T → Fin padded) (stop : Fin T) (ready : s.alive = true → Supported inside s.state.density)
    {out} (seen : out ∈ (R.kernel.logged.checkpoint (s,log) T tape stop).support) :
    out.1.alive = true → Supported inside out.1.state.density := by
  induction T generalizing s log out with
  | zero => exact stop.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) stop seen
    · intro reached
      have same : out = (s,log) := by simpa [Kernel.checkpoint,PMF.support_pure] using reached
      simpa [same] using ready
    · intro reached
      simp only [Kernel.checkpoint,Fin.cases_succ,Kernel.logged,Operations.kernel] at reached
      obtain ⟨o,read,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
      exact ih (R.advance s (tape 0) o) (log++[(tape 0,o)]) (Fin.tail tape) k
        (advance_supported inside R locality s (tape 0) o ready read) rest

open private OwfCommit.V19SourceCapture.prefix_eq_checkpoint from V19SourceCapture

/-- Follow the physical saved log to its sampled stop. Only the terminal
estimate is executed on the returned state. -/
theorem measure_supported (locality : Local inside R) {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (s : Memory d) (ready : Supported inside s.state.density)
    {out : V19SourceCapture.Capture T padded d estimates seeds indices fingerprints}
    (seen : out ∈ (V19SourceCapture.measure R s).support)
    {e : Fin estimates} {ρ : State d} (terminal : out.terminal = some (e,ρ)) : Supported inside ρ.density := by
  obtain ⟨stop,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨tape,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  rw [V19SourceCapture.atStop,OwfCommit.V19SourceCapture.prefix_eq_checkpoint] at rest
  obtain ⟨p,reached,last⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  obtain ⟨result,live,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp last
  change result = some (e,ρ) at terminal
  subst result
  obtain ⟨alive,est,eq⟩ := V19SourceCapture.terminal_posterior R p.1 e ρ live
  rw [eq]
  exact posterior_supported inside R.estimate (some e) (locality.estimate _) _
    (checkpoint_supported inside R locality T s [] tape stop (fun _ => ready) reached alive) est

end Source

section Guarded

open NativeSenderOpening V19PrivateStopping

variable {F : NativeTargetHash.Family} {C : Circuit} {W T sites padded estimates seeds indices fingerprints : ℕ}
  {Image : Type} [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
  (A : TwoPhaseCommitment.Schedule) (n : ℕ) (clock : V19OrderedRecorder.SourceClock A n)
  (active : Active A n)
  (ops : Fin (A.copies.count n) → Transcript → C.Control →
    Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (sector : Fin C.memory → Prop)

local notation "Mem" => (V19OrderedRecorder.Memory F A n W
  (V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites))

/-- Passage through the actual guarded capture preserves the sector on
each successful handoff. Unscheduled captures leave the state alone. -/
theorem guarded_supported (locality : ∀ i t c, Local sector (ops i t c)) (j : ℕ)
    (t : Transcript) (c : C.Control) (mem : Mem) (ρ : State C.memory) (ready : Supported sector ρ.density)
    {msg : Message} {next : Mem} {σ : State C.memory}
    (seen : some (msg,next,σ) ∈ ((V19SourceAbort.capture (F := F) (W := W) A n clock active ops j t c mem).run ρ).support) :
    Supported sector σ.density := by
  have unchanged (idle : (V19SourceAbort.capture (F := F) (W := W) A n clock active ops j t c mem).run ρ =
      PMF.pure (some ([],mem,ρ))) : Supported sector σ.density := by
    rw [idle] at seen
    have eq : some (msg,next,σ) = some ([],mem,ρ) := (PMF.mem_support_pure_iff _ _).mp seen
    have state : σ = ρ := congrArg (fun x => x.2.2) (Option.some.inj eq)
    rw [state]
    exact ready
  cases h : V19OrderedRecorder.sourceAt A n clock j with
  | none => exact unchanged (by simp [V19SourceAbort.capture,h,V19ScheduledRecorder.idle_run])
  | some i =>
    by_cases activeHere : active i = true
    · have atClock : clock.tick i = j := V19OrderedRecorder.sourceAt_some A n clock h
      rw [← atClock,V19SourceAbort.capture_at A n clock active ops i activeHere] at seen
      unfold V19SourceCapture.handoff at seen
      rw [PMF.map_comp] at seen
      obtain ⟨out,read,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
      cases terminal : out.terminal with
      | none => simp [Function.comp_apply,V19SourceAbort.handoffReport,V19SourceInstrument.splitHandoff,terminal] at eq
      | some last =>
        obtain ⟨e,state⟩ := last
        have report := congrArg (fun x : Option (Message × (Mem × State C.memory)) => x.map (fun p => p.2.2)) eq
        simp only [Function.comp_apply,V19SourceAbort.handoffReport,V19SourceInstrument.splitHandoff,terminal,Option.map_some] at report
        have same : state = σ := Option.some.inj report
        subst σ
        exact measure_supported sector (ops i t c) (locality i t c) ⟨true,ρ⟩ ready read terminal
    · exact unchanged (by simp [V19SourceAbort.capture,h,activeHere,V19ScheduledRecorder.idle_run])

end Guarded

end
end OwfCommit.V19CommonRootReachSource
