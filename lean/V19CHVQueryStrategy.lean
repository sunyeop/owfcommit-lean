import V19CHVPrefixExecution
import V19CHVQueryExecution

/-! Adapt a CHV strategy stopped before its honest tail to the native
pre-call interface. The native controller retains the original choice and
recorder memory and invokes the same joint output on the reached state. -/
namespace OwfCommit.V19CHVQueryStrategy

open InteractiveHashing NativeIHSource ProverInstruments
open V19HeavyParentInstrument V19OperationalPooledCHV V19PublicKey
open V19CHVPrefixExecution
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19CHVSourceInput.reportMap OwfCommit.V19CHVSourceInput.run_reportMap
  OwfCommit.V19CHVSourceInput.run_continue from V19CHVSourceInput
open private OwfCommit.V19CHVJointOracle.labels_pure from V19CHVJointOracle
open private OwfCommit.V19CHVOutputOracle.Control OwfCommit.V19CHVOutputOracle.Memory
  OwfCommit.V19CHVOutputOracle.Report from V19CHVOutputOracle
open private OwfCommit.V19CHVQueryExecution.completeTranscript from V19CHVQueryExecution

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "N₀" => X.recorder.circuit
local notation "P₀" => (V19OperationalPooledCHV.program X c j context)
local notation "valid₀" => ((V19Abort.rule I.wire f).valid n)
local notation "rounds₀" => (V19SourceExtraction.pivots n (d n))
local notation "width₀" => (V19Parameters.output n 0)
local notation "seeds₀" => (2 ^ V19SourceExtraction.fingerprintBits (d n) b)

local instance : Nonempty (Fin (V19SourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < seeds₀; positivity⟩⟩

/-- A stopped prefix reports its actual even wire coordinate and the
typed triangular transcript at its current pivot count. -/
abbrev Stop := Σ a : Fin (rounds₀+1), PublicTranscript a.val (width₀+(rounds₀-a.val)) × Coord X

abbrev StoppedQueries := (Schedule (normal := normal) c j context).Context → Pick X → Coord X →
  Program (Option (Stop X)) (N₀).memory

private theorem lengths {m : ℕ} (a : Fin (m+1)) : m-a.val+a.val = m :=
  Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt)

private abbrev Result (X : Native I f n normal sign accuracy b) := Tape n (d n) × Coord X

private def attachTail (a : Fin (rounds₀+1)) (p : PublicTranscript a.val (width₀+(rounds₀-a.val)))
    (τ : PublicTranscript (rounds₀-a.val) width₀) : Tape n (d n) :=
  OwfCommit.V19CHVQueryExecution.completeTranscript (lengths a)
    (V19CHVQueryExecution.appendTail (rounds₀-a.val) width₀ a.val p τ)

/-- The native fresh triangular rows start at the reached pivot. This
uses the same `finish` as the joint oracle, with a terminal report of
just the full transcript and new coordinate. -/
def tail (pick : Pick X) : Option (Stop X) → Program (Option (Result X)) (N₀).memory
  | none => Program.pure none (N₀).memory
  | some ⟨a,p,q⟩ =>
    V19CHVQueryExecution.finish N₀ valid₀ (V19CHVWireOracle.selectedOffset X c j pick)
      a.val (rounds₀-a.val) width₀ (fun τ q' => Program.pure
        (some (OwfCommit.V19CHVQueryExecution.completeTranscript (lengths a) τ,q')) (N₀).memory)
      (some (p,q))

/-- Feed the reached stop and its own posterior to the native tail. -/
def queries (K : StoppedQueries X c j context) : Queries X c j context := fun v pick q =>
  (K v pick q).continueWith (tail X c j pick)

theorem tail_law (pick : Pick X) (a : Fin (rounds₀+1))
    (p : PublicTranscript a.val (width₀+(rounds₀-a.val))) (q : Coord X) (ρ : State (N₀).memory) :
    ((tail X c j pick (some ⟨a,p,q⟩)).run ρ).map (V19CHVWireOracle.attach N₀) =
      ((V19CausalIH.wireSender N₀ valid₀ (V19CHVWireOracle.selectedOffset X c j pick)).run
        (rounds₀-a.val) width₀ a.val (q.1,q.2,ρ)).map
          (Option.map fun (τ,s) => (attachTail a p τ,s)) := by
  rw [tail,V19CHVQueryExecution.finish,OwfCommit.V19CHVSourceInput.run_continue,
    ← V19CHVWireOracle.honest_law,PMF.map_comp,← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | ⟨τ,q'⟩,σ⟩ <;>
    simp [Program.run_pure,PMF.pure_map,V19CHVWireOracle.attach,attachTail]

private def pairedAfter (control : OwfCommit.V19CHVOutputOracle.Control (contexts := contexts) X)
    (memory : OwfCommit.V19CHVOutputOracle.Memory X c) :
    Option (Result X) × State (N₀).memory → PMF (Option (OwfCommit.V19CHVOutputOracle.Report (contexts := contexts) X))
  | (none,_) => PMF.pure none
  | (some (τ,q),ρ) =>
    V19CHVJointOracle.labels (V19CHVOutputOracle.pairedProgram X c j context control τ memory (some q)) ρ

/-- Observe the direct joint oracle on a live stop, and keep all prefix
or tail abort mass as `none`. -/
def pairedAtStop (control : OwfCommit.V19CHVOutputOracle.Control (contexts := contexts) X)
    (memory : OwfCommit.V19CHVOutputOracle.Memory X c) :
    Option (Stop X) → Program (Option (OwfCommit.V19CHVOutputOracle.Report (contexts := contexts) X)) (N₀).memory
  | none => Program.pure none (N₀).memory
  | some ⟨a,p,q⟩ => V19CHVQueryExecution.selectedFinish X c j context control (lengths a)
    memory (some (p,q))

/-- Observing the native last call after the adapted tail is exactly
the coupled `selectedFinish` output on each reached stop and state. -/
theorem tail_paired_law (control : OwfCommit.V19CHVOutputOracle.Control (contexts := contexts) X)
    (memory : OwfCommit.V19CHVOutputOracle.Memory X c) (s : Option (Stop X)) (ρ : State (N₀).memory) :
    ((tail X c j control.2 s).run ρ).bind (pairedAfter X c j context control memory) =
      V19CHVJointOracle.labels (pairedAtStop X c j context control memory s) ρ := by
  rcases s with _ | ⟨a,p,q⟩
  · simp [tail,pairedAfter,pairedAtStop,OwfCommit.V19CHVJointOracle.labels_pure,PMF.pure_bind]
  · rw [tail,pairedAtStop,V19CHVQueryExecution.selectedFinish,V19CHVQueryExecution.finish,
      V19CHVQueryExecution.finish,Program.run_continueWith,PMF.bind_bind,V19CHVJointOracle.labels,
      OwfCommit.V19CHVSourceInput.run_continue]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with ⟨_ | ⟨τ,q'⟩,σ⟩
    · simp [Program.run_pure,pairedAfter,PMF.pure_bind,PMF.pure_map]
    · simp [Program.run_pure,PMF.pure_bind,pairedAfter,V19CHVJointOracle.labels]

private abbrev Context := (Schedule (normal := normal) c j context).Context

private def stopTest (v : Context (normal := normal) c j context) :
    Option (OwfCommit.V19CHVOutputOracle.Report (contexts := contexts) X) → Bool :=
  V19CHVLastStep.readyPairTest (P₀).index (V19CHVPrefixExecution.target (b := b) c j context v)
    (V19CHVPrefixExecution.good X c j context)

def observedAtStop (v : Context (normal := normal) c j context) (pick : Pick X)
    (memory : OwfCommit.V19CHVOutputOracle.Memory X c) (out : Option (Stop X) × State (N₀).memory) : PMF Bool :=
  (V19CHVJointOracle.labels (pairedAtStop X c j context (v.1,pick) memory out.1) out.2).map
    (stopTest X c j context v)

theorem tail_observed_law (v : Context (normal := normal) c j context) (pick : Pick X)
    (memory : OwfCommit.V19CHVOutputOracle.Memory X c) (s : Option (Stop X)) (ρ : State (N₀).memory) :
    ((tail X c j pick s).run ρ).bind (fun out =>
      V19CHVPrefixExecution.observedAfter X c j context v
        (out.1.map (fun p => (pick,memory,p)),out.2)) =
      observedAtStop X c j context v pick memory (s,ρ) := by
  unfold observedAtStop
  change _ = (V19CHVJointOracle.labels (pairedAtStop X c j context (v.1,pick) memory s) ρ).map _
  rw [← tail_paired_law X c j context (v.1,pick) memory s ρ,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | ⟨τ,q⟩,σ⟩
  · simp [V19CHVPrefixExecution.observedAfter,pairedAfter,stopTest,V19CHVLastStep.readyPairTest,PMF.pure_map]
  · rfl

private theorem report_bind {A B Y : Type} {m : ℕ} (P : Program A m) (f : A → B) (ρ : State m)
    (later : B × State m → PMF Y) :
    ((OwfCommit.V19CHVSourceInput.reportMap P f).run ρ).bind later =
      (P.run ρ).bind (fun p => later (f p.1,p.2)) := by
  have eq : (OwfCommit.V19CHVSourceInput.reportMap P f).run ρ = (P.run ρ).map
      (fun p => (f p.1,p.2)) := by
    simpa only [PMF.map_id,id_eq] using OwfCommit.V19CHVSourceInput.run_reportMap P f ρ id
  rw [eq,PMF.bind_map]
  rfl

/-- Observe the supplied CHV prefix followed directly by the per-stop
joint oracle, under the original selected-source preparation law. -/
def stoppedObservation (K : StoppedQueries X c j context) (v : Context (normal := normal) c j context) : PMF Bool :=
  ((V19CHVSourceInput.selectedProgram X c j).run (N₀).initial).bind fun
    | (some (pick,some (t,ctrl,memory)),ρ) =>
      ((K v pick (t,ctrl)).run ρ).bind (observedAtStop X c j context v pick memory)
    | _ => PMF.pure false

theorem observed_pmf_eq (K : StoppedQueries X c j context) (v : Context (normal := normal) c j context) :
    (V19CHVPrefixExecution.distribution X c j context (queries X c j context K) v).bind
      (V19CHVPrefixExecution.observedAfter X c j context v) = stoppedObservation X c j context K v := by
  unfold V19CHVPrefixExecution.distribution V19CHVPrefixExecution.prefixProgram stoppedObservation
  rw [Program.run_continueWith,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩,ρ⟩
  · simp [Program.run_pure,PMF.pure_bind,V19CHVPrefixExecution.observedAfter]
  · simp [Program.run_pure,PMF.pure_bind,V19CHVPrefixExecution.observedAfter]
  · change ((OwfCommit.V19CHVSourceInput.reportMap
        ((K v pick (t,ctrl)).continueWith (tail X c j pick))
        (Option.map fun o => (pick,memory,o))).run ρ).bind _ = _
    rw [report_bind,Program.run_continueWith,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext p
    exact tail_observed_law X c j context v pick memory p.1 p.2

theorem observed_eq (K : StoppedQueries X c j context) (v : Context (normal := normal) c j context) :
    V19CHVPrefixExecution.observed X c j context (queries X c j context K) v =
      ((stoppedObservation X c j context K v) true).toReal :=
  congrArg (fun μ : PMF Bool => (μ true).toReal) (observed_pmf_eq X c j context K v)

open private OwfCommit.V19FixedCHVEndpoint.extractionDenominator from V19FixedCHVEndpoint

/-- External fixed-accuracy CHV guarantee on the original oracle: the
strategy reports its stopping prefix, the native sender runs the honest
remaining rows, and a single original joint-output call is scored. -/
def Success (K : StoppedQueries X c j context) (constant : ℕ+) (ε : ℝ) : Prop :=
  0 < ε → ε < V19CHVHonestExecution.score X c j context →
    ε ^ 2 / OwfCommit.V19FixedCHVEndpoint.extractionDenominator (d := d) (n := n) constant ≤
      ∑ v, (V19CHVPrefixExecution.Schedule (normal := normal) c j context).weight v *
        ((stoppedObservation X c j context K v) true).toReal

theorem success_iff (K : StoppedQueries X c j context) (constant : ℕ+) (ε : ℝ) :
    Success X c j context K constant ε ↔
      V19CHVPrefixExecution.Extracts X c j context (queries X c j context K) constant ε := by
  simp only [Success,V19CHVPrefixExecution.Extracts,V19CHVPrefixExecution.meanObserved,observed_eq]

end
end OwfCommit.V19CHVQueryStrategy
