import V19CHVOutputOracle
import V19CHVLastStep

/-! Checked output on the actual native post-IH continuation. The retained
classical coordinate identifies the verification data on a successful path. -/
namespace OwfCommit.V19CHVReturnedOracle

open ClassicalInteraction InteractiveHashing NativeSenderOpening ProverInstruments
open V19PublicKey V19OperationalPooledCHV NativeIHSource
open V19HeavyParentInstrument V19CHVLastStep
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option backward.isDefEq.lazyWhnfCore false

attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19CHVOutputOracle.Control OwfCommit.V19CHVOutputOracle.Memory
  OwfCommit.V19CHVOutputOracle.readyAt OwfCommit.V19CHVOutputOracle.endpoint
  OwfCommit.V19CHVOutputOracle.Report from V19CHVOutputOracle
open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open private OwfCommit.V19CHVJointOracle.labels_report OwfCommit.V19CHVJointOracle.labels_pure
  from V19CHVJointOracle

private def attach {A Y : Type} {m : ℕ} (a : A) (P : Program (Option Y) m) :
    Program (Option (A × Y)) m :=
  OwfCommit.V19CHVSourceInput.reportMap P (Option.map fun y => (a,y))

private def taggedTest {A Y : Type} (test : A → Option Y → Bool) : Option (A × Y) → Bool
  | none => false
  | some (a,y) => test a (some y)

private theorem attach_mass {A Y : Type} {m : ℕ} (a : A) (P : Program (Option Y) m)
    (ρ : State m) (test : A → Option Y → Bool) (abort : test a none = false) :
    mass (V19CHVJointOracle.labels (attach a P) ρ) (taggedTest test) =
      mass (V19CHVJointOracle.labels P ρ) (test a) := by
  rw [attach, OwfCommit.V19CHVJointOracle.labels_report, mass, PMF.map_comp]
  change (V19CHVJointOracle.labels P ρ).map _ true = (V19CHVJointOracle.labels P ρ).map _ true
  congr 2
  funext y
  cases y with
  | none => exact abort.symm
  | some y => rfl

private theorem attach_forget {A Y : Type} {m : ℕ} (a : A) (P : Program (Option Y) m)
    (ρ : State m) :
    (V19CHVJointOracle.labels (attach a P) ρ).map (Option.map Prod.snd) =
      V19CHVJointOracle.labels P ρ := by
  rw [attach, OwfCommit.V19CHVJointOracle.labels_report, PMF.map_comp]
  convert PMF.map_id (V19CHVJointOracle.labels P ρ) using 2
  funext y
  cases y <;> rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit
local notation "P₀" => (V19OperationalPooledCHV.program X c j context)
local notation "seeds₀" => (2 ^ V19SourceExtraction.fingerprintBits (d n) b)

local instance : Nonempty (Fin (V19SourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < seeds₀; positivity⟩⟩

variable (ctrl : OwfCommit.V19CHVOutputOracle.Control (contexts := contexts) X)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (memory : OwfCommit.V19CHVOutputOracle.Memory X c)
  (target : Bits (V19Parameters.output n 0 + V19SourceExtraction.pivots n (d n)))

local notation "Coord" => (V19CHVWireOracle.Coordinate N₀)
local notation "ReadyAt" => (OwfCommit.V19CHVOutputOracle.readyAt X c j context ctrl τ memory)
local notation "Original" => (OwfCommit.V19CHVOutputOracle.endpoint X c j context ctrl τ memory)

private def checkedAt (q : Coord) :=
  V19CHVSharedTerminal.readyChecked P₀ ctrl τ (ReadyAt q (N₀).initial) target

/-- The checked terminal uses its supplied quantum input. Changing the
formal ready state's posterior does not change the selected gate. -/
theorem checkedAt_state_independent (q : Coord) (σ : State (N₀).memory) :
    checkedAt X c j context ctrl τ memory target q =
      V19CHVSharedTerminal.readyChecked P₀ ctrl τ (ReadyAt q σ) target := rfl

/-- Actual checked post-IH oracle. An aborted completion produces no
witness. Successful paths retain the exact completed verification row. -/
def returnedProgram := V19CHVOutputOracle.completeWith X c j ctrl (fun q : Coord =>
  attach q (checkedAt X c j context ctrl τ memory target q))

/-- The honest joint report with its completed classical coordinate retained
for analysis. This refinement does not change its native gate. -/
def taggedPairProgram := V19CHVOutputOracle.completeWith X c j ctrl (fun q : Coord =>
  attach q (Original q))

/-- Forgetting the extra coordinate gives exactly the original pair oracle. -/
theorem taggedPair_forget (q : Option Coord) (σ : State (N₀).memory) :
    (V19CHVJointOracle.labels (taggedPairProgram X c j context ctrl τ memory q) σ).map
      (Option.map Prod.snd) =
    V19CHVJointOracle.labels (V19CHVOutputOracle.pairedProgram X c j context ctrl τ memory q) σ := by
  cases q with
  | none =>
    simp only [taggedPairProgram,V19CHVOutputOracle.pairedProgram,V19CHVOutputOracle.completeWith,
      OwfCommit.V19CHVJointOracle.labels_pure,PMF.pure_map]
    rfl
  | some q =>
    rw [taggedPairProgram,V19CHVOutputOracle.pairedProgram,V19CHVOutputOracle.completeWith_labels,
      V19CHVOutputOracle.completeWith_labels,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with ⟨_ | tag,ρ⟩
    · simp only [PMF.pure_map]; rfl
    · exact attach_forget tag (Original tag) ρ

/-- Every reported basis witness comes from a path of the native checked
terminal at exactly the completed public row bundled with the report. -/
theorem returned_path (q : Option Coord) (σ : State (N₀).memory) (tag : Coord)
    (e : Fin (Q).estimates) (g : Fin seeds₀) (w : Fin (N₀).memory)
    (seen : some (tag,e,g,w) ∈
      (V19CHVJointOracle.labels (returnedProgram X c j context ctrl τ memory target q) σ).support) :
    ∃ path : (V19CHVSharedTerminal.readyChecked P₀ ctrl τ (ReadyAt tag (N₀).initial) target).Path,
      (V19CHVSharedTerminal.readyChecked P₀ ctrl τ (ReadyAt tag (N₀).initial) target).report path =
        some (e,g,w) := by
  cases q with
  | none =>
    simp [returnedProgram,V19CHVOutputOracle.completeWith,
      OwfCommit.V19CHVJointOracle.labels_pure] at seen
  | some q =>
    rw [returnedProgram,V19CHVOutputOracle.completeWith_labels] at seen
    obtain ⟨⟨output,ρ⟩,_,terminal⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    cases output with
    | none => simp at terminal
    | some completed =>
      change some (tag,e,g,w) ∈ (V19CHVJointOracle.labels
        (attach completed (checkedAt X c j context ctrl τ memory target completed)) ρ).support at terminal
      rw [attach,OwfCommit.V19CHVJointOracle.labels_report] at terminal
      obtain ⟨last,lastSeen,reported⟩ := (PMF.mem_support_map_iff _ _ _).mp terminal
      cases last with
      | none => simp at reported
      | some witness =>
        change some (completed,witness) = some (tag,e,g,w) at reported
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj reported)
        rw [V19CHVJointOracle.labels,Program.run_labels] at lastSeen
        obtain ⟨path,_,value⟩ := (PMF.mem_support_map_iff _ _ _).mp lastSeen
        exact ⟨path,value⟩

/-- A comparison at each completed classical row lifts through the common
native completion, including abort, on the same arbitrary rewound input. -/
theorem completeTagged_le {A B : Type}
    (first : Coord → Program (Option A) (N₀).memory)
    (second : Coord → Program (Option B) (N₀).memory)
    (accepts : Coord → Option A → Bool) (succeeds : Coord → Option B → Bool)
    (abortA : ∀ tag, accepts tag none = false) (abortB : ∀ tag, succeeds tag none = false)
    (pointwise : ∀ tag ρ, mass (V19CHVJointOracle.labels (first tag) ρ) (accepts tag) ≤
      mass (V19CHVJointOracle.labels (second tag) ρ) (succeeds tag))
    (q : Option Coord) (σ : State (N₀).memory) :
    mass (V19CHVJointOracle.labels (V19CHVOutputOracle.completeWith X c j ctrl
      (fun tag => attach tag (first tag)) q) σ) (taggedTest accepts) ≤
    mass (V19CHVJointOracle.labels (V19CHVOutputOracle.completeWith X c j ctrl
      (fun tag => attach tag (second tag)) q) σ) (taggedTest succeeds) := by
  cases q with
  | none =>
    simp only [V19CHVOutputOracle.completeWith, OwfCommit.V19CHVJointOracle.labels_pure,
      mass, PMF.pure_map, taggedTest, PMF.pure_apply]; rfl
  | some q =>
    rw [V19CHVOutputOracle.completeWith_labels,V19CHVOutputOracle.completeWith_labels]
    apply bind_le
    intro out _
    rcases out with ⟨_ | tag,ρ⟩
    · simp only [mass, PMF.pure_map, taggedTest, PMF.pure_apply]; rfl
    · exact (attach_mass tag (first tag) ρ accepts (abortA tag)).trans_le
        ((pointwise tag ρ).trans_eq (attach_mass tag (second tag) ρ succeeds (abortB tag)).symm)

variable (good : Fin contexts →
  Bits (V19Parameters.output n 0 + V19SourceExtraction.pivots n (d n)) →
  NativeSourcePair.Observation (2 ^ V19SourceExtraction.fingerprintBits (d n) b) (2^b) → Bool)

/-- A returned witness is scored with its own native decoder, selected by
the recorded completed row. A missing witness always rejects. -/
def returnedTest := taggedTest (fun q : Coord =>
  readyWitnessTest P₀ ctrl τ (ReadyAt q (N₀).initial) target good)

/-- A verified return of the given target has at least the original pair
probability for that target, on every post-rewind state. Both experiments
perform the same completion before reaching their distinct readouts. -/
theorem returned_le (q : Option Coord) (σ : State (N₀).memory) :
    mass (V19CHVJointOracle.labels (V19CHVOutputOracle.pairedProgram X c j context ctrl τ memory q) σ)
        (readyPairTest (P₀).index target good) ≤
      mass (V19CHVJointOracle.labels (returnedProgram X c j context ctrl τ memory target q) σ)
        (returnedTest X c j context ctrl τ memory target good) := by
  let test := readyPairTest (d := (N₀).memory) (P₀).index target good
  have forget := taggedPair_forget X c j context ctrl τ memory q σ
  have score :
      mass (V19CHVJointOracle.labels (taggedPairProgram X c j context ctrl τ memory q) σ)
          (taggedTest fun _ => test) =
        mass (V19CHVJointOracle.labels (V19CHVOutputOracle.pairedProgram X c j context ctrl τ memory q) σ) test := by
    rw [← forget]
    simp only [mass, PMF.map_comp]
    congr 2
    funext report
    cases report with
    | none => rfl
    | some a => rfl
  rw [← score]
  apply completeTagged_le (X := X) (c := c) (j := j) (ctrl := ctrl)
  · intro _
    rfl
  · intro _
    rfl
  · intro tag ρ
    change mass (V19CHVJointOracle.labels (Original tag) ρ) test ≤
      mass (V19CHVJointOracle.labels (checkedAt X c j context ctrl τ memory target tag) ρ)
        (readyWitnessTest P₀ ctrl τ (ReadyAt tag (N₀).initial) target good)
    rw [V19CHVOutputOracle.endpoint_state_independent X c j context ctrl τ memory tag (N₀).initial,
      ← V19CHVSharedTerminal.readyHonest_law]
    exact ready_le P₀ ctrl τ (ReadyAt tag (N₀).initial) target good ρ

end
end OwfCommit.V19CHVReturnedOracle
