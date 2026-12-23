import V19CHVWireOracle
import V19CHVJointOracle

/-! The last CHV oracle completes the source jobs on the supplied register.
The terminal gate is selected by the returned classical control only, so it
can also run on a rewound register entangled with a separate reference. -/
namespace OwfCommit.V19CHVOutputOracle

open ClassicalInteraction InteractiveHashing NativeSenderOpening ProverInstruments
open V19PublicKey V19OperationalPooledCHV NativeIHSource V19PrivateStopping
open V19HeavyParentInstrument
open scoped Classical ENNReal ComplexOrder
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option backward.isDefEq.lazyWhnfCore false

attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19HeavyCapturedCut.recording from V19HeavyCapturedCut
open private OwfCommit.V19CHVSourceInput.run_continue from V19CHVSourceInput

private abbrev orAbort {Y Z : Type} {m : ℕ} (last : Y → Program (Option Z) m) :
    Option Y → Program (Option Z) m := fun out => out.elim (Program.pure none m) last

private theorem orAbort_labels {Y Z : Type} {m : ℕ} (P : Program (Option Y) m)
    (last : Y → Program (Option Z) m) (σ : State m) :
    V19CHVJointOracle.labels (P.continueWith (orAbort last)) σ = (P.run σ).bind (fun
      | (none,_) => PMF.pure none
      | (some tag,ρ) => V19CHVJointOracle.labels (last tag) ρ) := by
  rw [V19CHVJointOracle.labels, OwfCommit.V19CHVSourceInput.run_continue]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | tag,ρ⟩
  · simp [orAbort,PMF.pure_map]
  · rfl

private theorem continue_branch {Y Z : Type} {m r : ℕ} (P : Program Y m) (next : Y → Program Z m)
    (ρ : JointOperator m r) (path : (P.continueWith next).Path) :
    let J := (P.continueWith next).instrument
    InstrumentDilation.recover J path (InstrumentDilation.apply J ρ) =
      (next (P.report path.1)).instrument.branch path.2 (P.instrument.branch path.1 ρ) :=
  (InstrumentDilation.recover_apply _ path ρ).trans
    (keepDependent_branch P.instrument (fun a => (next (P.report a)).instrument) ρ path.1 path.2)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit
local notation "D₀" => (OwfCommit.V19HeavyCapturedCut.recording I f N₀ n normal
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)
local notation "P₀" => (V19OperationalPooledCHV.program X c j context)
local notation "rows₀" => (V19SourceExtraction.pivots n (d n))
local notation "width₀" => (V19Parameters.output n 0)
local notation "seeds₀" => (2 ^ V19SourceExtraction.fingerprintBits (d n) b)

local instance : Nonempty (Fin (V19SourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < seeds₀; positivity⟩⟩

private abbrev Report :=
  NativePairReadout.Readouts (Θ := Fin contexts) (m := rows₀) (k := width₀) (d := (N₀).memory)
    (seeds := seeds₀) (indices := V19ProtectedMiss.indicesAt n) (fingerprints := 2^b)

private abbrev Control := Fin contexts × Choice (Q).T (V19ProtectedMiss.sitesAt I f n) (Q).padded

variable (ctrl : Control (contexts := contexts) X)

/-- Complete the remaining source jobs under the same controller, then
select the terminal circuit by the completed transcript and control. -/
def completeWith {Y : Type} (last : V19CHVWireOracle.Coordinate N₀ → Program (Option Y) (N₀).memory) :
    Option (V19CHVWireOracle.Coordinate N₀) → Program (Option Y) (N₀).memory
  | none => Program.pure none (N₀).memory
  | some q => (V19CHVWireOracle.completeProgram X c j ctrl.1 ctrl.2 q).continueWith (orAbort last)

theorem completeWith_labels {Y : Type}
    (last : V19CHVWireOracle.Coordinate N₀ → Program (Option Y) (N₀).memory)
    (q : V19CHVWireOracle.Coordinate N₀) (σ : State (N₀).memory) :
    V19CHVJointOracle.labels (completeWith X c j ctrl last (some q)) σ =
      ((V19CHVWireOracle.completeProgram X c j ctrl.1 ctrl.2 q).run σ).bind (fun
        | (none,_) => PMF.pure none
        | (some tag,ρ) => V19CHVJointOracle.labels (last tag) ρ) := by
  rw [completeWith]
  rw [orAbort_labels]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | tag,ρ⟩ <;> rfl

private abbrev Memory := (D₀).Memory

variable (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (memory : Memory X c)

private abbrev nativeControl : (P₀).Control := ctrl

private abbrev readyAt (q : V19CHVWireOracle.Coordinate N₀) (σ : State (N₀).memory) :=
  V19CHVWireOracle.ready X c j context ctrl.1 ctrl.2 τ ⟨q.1,q.2,σ,memory⟩

private def endpoint (q : V19CHVWireOracle.Coordinate N₀) : Program (Option (Report (contexts := contexts) X)) (N₀).memory :=
  V19CHVJointOracle.readyProgram P₀ (nativeControl X c j context ctrl) τ
    (readyAt X c j context ctrl τ memory q (N₀).initial)

/-- Only the classical completed row determines this gate. Its input state
is the actual register, so no earlier ready-state initialization occurs. -/
theorem endpoint_state_independent (q : V19CHVWireOracle.Coordinate N₀) (σ : State (N₀).memory) :
    endpoint X c j context ctrl τ memory q =
      V19CHVJointOracle.readyProgram P₀ (nativeControl X c j context ctrl) τ
        (readyAt X c j context ctrl τ memory q σ) := by
  rfl

/-- The original joint output circuit, with the first opening kept coarse
and only the second opening read in full. Invalid input tags abort. -/
def pairedProgram : Option (V19CHVWireOracle.Coordinate N₀) →
    Program (Option (Report (contexts := contexts) X)) (N₀).memory :=
  completeWith X c j ctrl (endpoint X c j context ctrl τ memory)

/-- On every post-IH input state, the compiled final operation uses the
actual conditional states from completion and returns the native records. -/
theorem paired_law (q : V19CHVWireOracle.Coordinate N₀) (σ : State (N₀).memory) :
    V19CHVJointOracle.labels (pairedProgram X c j context ctrl τ memory (some q)) σ =
      ((P₀).complete ctrl.1 ctrl.2 τ ⟨q.1,q.2,σ,memory⟩).bind (fun
        | none => PMF.pure none
        | some B => NativePairReadout.readReady P₀ ctrl τ B) := by
  let p : Row D₀ := ⟨q.1,q.2,σ,memory⟩
  rw [pairedProgram,completeWith_labels,← V19CHVWireOracle.complete_law X c j context ctrl.1 ctrl.2 τ p,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | ⟨t,control⟩,ρ⟩
  · rfl
  · let B := V19CHVWireOracle.ready X c j context ctrl.1 ctrl.2 τ ⟨t,control,ρ,memory⟩
    change V19CHVJointOracle.labels (endpoint X c j context ctrl τ memory (t,control)) ρ =
      NativePairReadout.readReady P₀ ctrl τ B
    rw [endpoint_state_independent X c j context ctrl τ memory (t,control) ρ]
    exact V19CHVJointOracle.readyProgram_law P₀ ctrl τ B

open Matrix RewindCircuit

/-- The physical forward unitary uses the same initialized history space
for every post-rewind register. -/
theorem paired_initialized (q : Option (V19CHVWireOracle.Coordinate N₀)) :
    let J := (pairedProgram X c j context ctrl τ memory q).instrument
    (InstrumentDilation.unitary J : Operator ((N₀).memory * InstrumentDilation.workspace J)) *
      InstrumentDilation.zeroEmbedding (N₀).memory (InstrumentDilation.blank J) = InstrumentDilation.embed J :=
  InstrumentDilation.unitary_initialized _

/-- On a live coordinate the recovered joint branch is the completion
branch followed by the selected coarse/full branch on its own posterior
operator. The full additional reference, including off-diagonals, survives. -/
theorem paired_branch (q : V19CHVWireOracle.Coordinate N₀) {r : ℕ} (ρ : JointOperator (N₀).memory r)
    (path : (pairedProgram X c j context ctrl τ memory (some q)).Path) :
    let C₁ := V19CHVWireOracle.completeProgram X c j ctrl.1 ctrl.2 q
    let out := C₁.report path.1
    let C₂ := out.elim (Program.pure none (N₀).memory) (endpoint X c j context ctrl τ memory)
    let J := (pairedProgram X c j context ctrl τ memory (some q)).instrument
    InstrumentDilation.recover J path (InstrumentDilation.apply J ρ) =
      C₂.instrument.branch path.2 (C₁.instrument.branch path.1 ρ) := by
  exact continue_branch (V19CHVWireOracle.completeProgram X c j ctrl.1 ctrl.2 q)
    (orAbort (endpoint X c j context ctrl τ memory)) ρ path

end
end OwfCommit.V19CHVOutputOracle
