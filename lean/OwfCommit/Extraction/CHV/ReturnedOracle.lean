import OwfCommit.Extraction.CHV.OutputOracle
import OwfCommit.Extraction.CHV.LastStep

/-! Checked output on the actual native post-IH continuation. The retained
classical coordinate identifies the verification data on a successful path. -/
namespace OwfCommit.CHVReturnedOracle

open ClassicalInteraction InteractiveHashing NativeSenderOpening ProverInstruments
open PublicHashKey OperationalPooledCHV NativeIHSource
open HeavyParentInstrument CHVLastStep
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option backward.isDefEq.lazyWhnfCore false

attribute [local irreducible] ProtocolGrid.schedule

open private OwfCommit.CHVOutputOracle.Control OwfCommit.CHVOutputOracle.Memory
  OwfCommit.CHVOutputOracle.readyAt OwfCommit.CHVOutputOracle.endpoint
  OwfCommit.CHVOutputOracle.Report from OwfCommit.Extraction.CHV.OutputOracle
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open private OwfCommit.CHVJointOracle.labels_report OwfCommit.CHVJointOracle.labels_pure
  from OwfCommit.Extraction.CHV.JointOracle

private def attach {A Y : Type} {m : ℕ} (a : A) (P : Program (Option Y) m) :
    Program (Option (A × Y)) m :=
  OwfCommit.CHVSourceInput.reportMap P (Option.map fun y => (a,y))

private def taggedTest {A Y : Type} (test : A → Option Y → Bool) : Option (A × Y) → Bool
  | none => false
  | some (a,y) => test a (some y)

private theorem attach_mass {A Y : Type} {m : ℕ} (a : A) (P : Program (Option Y) m)
    (ρ : State m) (test : A → Option Y → Bool) (abort : test a none = false) :
    mass (CHVJointOracle.labels (attach a P) ρ) (taggedTest test) =
      mass (CHVJointOracle.labels P ρ) (test a) := by
  rw [attach, OwfCommit.CHVJointOracle.labels_report, mass, PMF.map_comp]
  change (CHVJointOracle.labels P ρ).map _ true = (CHVJointOracle.labels P ρ).map _ true
  congr 2
  funext y
  cases y with
  | none => exact abort.symm
  | some y => rfl

private theorem attach_forget {A Y : Type} {m : ℕ} (a : A) (P : Program (Option Y) m)
    (ρ : State m) :
    (CHVJointOracle.labels (attach a P) ρ).map (Option.map Prod.snd) =
      CHVJointOracle.labels P ρ := by
  rw [attach, OwfCommit.CHVJointOracle.labels_report, PMF.map_comp]
  convert PMF.map_id (CHVJointOracle.labels P ρ) using 2
  funext y
  cases y <;> rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit
local notation "P₀" => (OperationalPooledCHV.program X c j context)
local notation "seeds₀" => (2 ^ TreeSourceExtraction.fingerprintBits (d n) b)

local instance : Nonempty (Fin (TreeSourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < seeds₀; positivity⟩⟩

variable (ctrl : OwfCommit.CHVOutputOracle.Control (contexts := contexts) X)
  (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
  (memory : OwfCommit.CHVOutputOracle.Memory X c)
  (target : Bits (ThresholdParameters.output n 0 + TreeSourceExtraction.pivots n (d n)))

local notation "Coord" => (CHVWireOracle.Coordinate N₀)
local notation "ReadyAt" => (OwfCommit.CHVOutputOracle.readyAt X c j context ctrl τ memory)
local notation "Original" => (OwfCommit.CHVOutputOracle.endpoint X c j context ctrl τ memory)

private def checkedAt (q : Coord) :=
  CHVSharedTerminal.readyChecked P₀ ctrl τ (ReadyAt q (N₀).initial) target

/-- The checked terminal uses its supplied quantum input. Changing the
formal ready state's posterior does not change the selected gate. -/
theorem checkedAt_state_independent (q : Coord) (σ : State (N₀).memory) :
    checkedAt X c j context ctrl τ memory target q =
      CHVSharedTerminal.readyChecked P₀ ctrl τ (ReadyAt q σ) target := rfl

/-- Actual checked post-IH oracle. An aborted completion produces no
witness. Successful paths retain the exact completed verification row. -/
def returnedProgram := CHVOutputOracle.completeWith X c j ctrl (fun q : Coord =>
  attach q (checkedAt X c j context ctrl τ memory target q))

/-- The honest joint report with its completed classical coordinate retained
for analysis. This refinement does not change its native gate. -/
def taggedPairProgram := CHVOutputOracle.completeWith X c j ctrl (fun q : Coord =>
  attach q (Original q))

/-- Forgetting the extra coordinate gives exactly the original pair oracle. -/
theorem taggedPair_forget (q : Option Coord) (σ : State (N₀).memory) :
    (CHVJointOracle.labels (taggedPairProgram X c j context ctrl τ memory q) σ).map
      (Option.map Prod.snd) =
    CHVJointOracle.labels (CHVOutputOracle.pairedProgram X c j context ctrl τ memory q) σ := by
  cases q with
  | none =>
    simp only [taggedPairProgram,CHVOutputOracle.pairedProgram,CHVOutputOracle.completeWith,
      OwfCommit.CHVJointOracle.labels_pure,PMF.pure_map]
    rfl
  | some q =>
    rw [taggedPairProgram,CHVOutputOracle.pairedProgram,CHVOutputOracle.completeWith_labels,
      CHVOutputOracle.completeWith_labels,PMF.map_bind]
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
      (CHVJointOracle.labels (returnedProgram X c j context ctrl τ memory target q) σ).support) :
    ∃ path : (CHVSharedTerminal.readyChecked P₀ ctrl τ (ReadyAt tag (N₀).initial) target).Path,
      (CHVSharedTerminal.readyChecked P₀ ctrl τ (ReadyAt tag (N₀).initial) target).report path =
        some (e,g,w) := by
  cases q with
  | none =>
    simp [returnedProgram,CHVOutputOracle.completeWith,
      OwfCommit.CHVJointOracle.labels_pure] at seen
  | some q =>
    rw [returnedProgram,CHVOutputOracle.completeWith_labels] at seen
    obtain ⟨⟨output,ρ⟩,_,terminal⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    cases output with
    | none => simp at terminal
    | some completed =>
      change some (tag,e,g,w) ∈ (CHVJointOracle.labels
        (attach completed (checkedAt X c j context ctrl τ memory target completed)) ρ).support at terminal
      rw [attach,OwfCommit.CHVJointOracle.labels_report] at terminal
      obtain ⟨last,lastSeen,reported⟩ := (PMF.mem_support_map_iff _ _ _).mp terminal
      cases last with
      | none => simp at reported
      | some witness =>
        change some (completed,witness) = some (tag,e,g,w) at reported
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj reported)
        rw [CHVJointOracle.labels,Program.run_labels] at lastSeen
        obtain ⟨path,_,value⟩ := (PMF.mem_support_map_iff _ _ _).mp lastSeen
        exact ⟨path,value⟩

/-- A comparison at each completed classical row lifts through the common
native completion, including abort, on the same arbitrary rewound input. -/
theorem completeTagged_le {A B : Type}
    (first : Coord → Program (Option A) (N₀).memory)
    (second : Coord → Program (Option B) (N₀).memory)
    (accepts : Coord → Option A → Bool) (succeeds : Coord → Option B → Bool)
    (abortA : ∀ tag, accepts tag none = false) (abortB : ∀ tag, succeeds tag none = false)
    (pointwise : ∀ tag ρ, mass (CHVJointOracle.labels (first tag) ρ) (accepts tag) ≤
      mass (CHVJointOracle.labels (second tag) ρ) (succeeds tag))
    (q : Option Coord) (σ : State (N₀).memory) :
    mass (CHVJointOracle.labels (CHVOutputOracle.completeWith X c j ctrl
      (fun tag => attach tag (first tag)) q) σ) (taggedTest accepts) ≤
    mass (CHVJointOracle.labels (CHVOutputOracle.completeWith X c j ctrl
      (fun tag => attach tag (second tag)) q) σ) (taggedTest succeeds) := by
  cases q with
  | none =>
    simp only [CHVOutputOracle.completeWith, OwfCommit.CHVJointOracle.labels_pure,
      mass, PMF.pure_map, taggedTest, PMF.pure_apply]; rfl
  | some q =>
    rw [CHVOutputOracle.completeWith_labels,CHVOutputOracle.completeWith_labels]
    apply bind_le
    intro out _
    rcases out with ⟨_ | tag,ρ⟩
    · simp only [mass, PMF.pure_map, taggedTest, PMF.pure_apply]; rfl
    · exact (attach_mass tag (first tag) ρ accepts (abortA tag)).trans_le
        ((pointwise tag ρ).trans_eq (attach_mass tag (second tag) ρ succeeds (abortB tag)).symm)

variable (good : Fin contexts →
  Bits (ThresholdParameters.output n 0 + TreeSourceExtraction.pivots n (d n)) →
  NativeSourcePair.Observation (2 ^ TreeSourceExtraction.fingerprintBits (d n) b) (2^b) → Bool)

/-- A returned witness is scored with its own native decoder, selected by
the recorded completed row. A missing witness always rejects. -/
def returnedTest := taggedTest (fun q : Coord =>
  readyWitnessTest P₀ ctrl τ (ReadyAt q (N₀).initial) target good)

/-- A verified return of the given target has at least the original pair
probability for that target, on every post-rewind state. Both experiments
perform the same completion before reaching their distinct readouts. -/
theorem returned_le (q : Option Coord) (σ : State (N₀).memory) :
    mass (CHVJointOracle.labels (CHVOutputOracle.pairedProgram X c j context ctrl τ memory q) σ)
        (readyPairTest (P₀).index target good) ≤
      mass (CHVJointOracle.labels (returnedProgram X c j context ctrl τ memory target q) σ)
        (returnedTest X c j context ctrl τ memory target good) := by
  let test := readyPairTest (d := (N₀).memory) (P₀).index target good
  have forget := taggedPair_forget X c j context ctrl τ memory q σ
  have score :
      mass (CHVJointOracle.labels (taggedPairProgram X c j context ctrl τ memory q) σ)
          (taggedTest fun _ => test) =
        mass (CHVJointOracle.labels (CHVOutputOracle.pairedProgram X c j context ctrl τ memory q) σ) test := by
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
    change mass (CHVJointOracle.labels (Original tag) ρ) test ≤
      mass (CHVJointOracle.labels (checkedAt X c j context ctrl τ memory target tag) ρ)
        (readyWitnessTest P₀ ctrl τ (ReadyAt tag (N₀).initial) target good)
    rw [CHVOutputOracle.endpoint_state_independent X c j context ctrl τ memory tag (N₀).initial,
      ← CHVSharedTerminal.readyHonest_law]
    exact ready_le P₀ ctrl τ (ReadyAt tag (N₀).initial) target good ρ

end
end OwfCommit.CHVReturnedOracle
