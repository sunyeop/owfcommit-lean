import OwfCommit.Recording.Controller.Local

/-! The two active site clocks are the exact cuts at which the native
recorder selects a prefix and a mask. -/
namespace OwfCommit.RecorderControllerLocal

open RecorderControllerLocal (Measurements assemble)
open RecorderControllerNative (Operational Routines Pieces slice trial slot stages)
open Matrix ClassicalInteraction RetainedWorkspace HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening HeavyWorkspaceSender
open MeasuredProgramPlan ResponseSamplerLink RecorderControllerLink
open PublicHashKey RecorderControllerErase RecorderControllerDriver RecorderControllerSetup
open HeavyParentInstrument ResponseSamplerDriver
open RepairOperation (Build Exact localPull ipull)
open TrialSubspace (Run)
open RootCircuitRead (RecordMatch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "W" => (installed G b).W
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Copy" => Fin ((S).copies.count n)
local notation "H" => (PublicTheorem.protocol I.wire f).rounds n
local notation "E" => RootTerminalEstimate.Label (G.precision b)
local notation "Seeds" => 2^TreeSourceExtraction.fingerprintBits (d n) b
local notation "Ctrl" => G.circuit.Control

variable {p k s m l r : ℕ} (P : Pieces G b p k s m l r)
variable (e : Fin G.circuit.memory ↪ Fin (2^p))
local notation "enc" => RecorderControllerSetup.inner G (slice e)


local instance : Fintype (X).Outcome := (X).finiteOutcome
local instance : Fintype (X).Estimate := (X).finiteEstimate

local notation "mode" => CommonPhysicalRoot.select I f G.circuit n
local notation "eta" => PublicRepairSchedule.η (G.precision b) / 2

private theorem selected {A : Type} (o : Option A) (f : A → Bool) {x : A}
    (h : o.filter f = some x) : o = some x := by
  cases o with
  | none => simp at h
  | some y =>
    by_cases p : f y = true
    · simpa [Option.filter,p] using h
    · simp [Option.filter,p] at h

theorem source_cut (c : Fin ((S).componentsPred n+1)) {j : ℕ} {i : Copy}
    (hi : sourceSite (I := I) (f := f) (normal := h) c j = some i) :
    FreshParent.sourceCut I.wire f n h i = j :=
  OrderedRecorder.sourceAt_some S n (OrderedRecorder.SourceClock.native I.wire f n h)
    (selected _ (PrivateStopping.componentActive S n c) hi)

theorem root_cut (c : Fin ((S).componentsPred n+1)) {j : ℕ} {i : Copy}
    (hi : rootSite (I := I) (f := f) c j = some i) :
    PreKeyExecution.boundary S n i = j :=
  Nat.succ.inj (PrivateStopping.scheduled_some S n
    (selected _ (PrivateStopping.componentActive S n c) hi))

local notation "src" => FreshParent.sourceCut I.wire f n h
local notation "dst" => PreKeyExecution.boundary S n

structure Laws (A : Measurements G b p k l r) : Prop where
  estimate : ∀ t u i,
    ∀ B, enc (eval (A.estimate (src i) t u i).plan l [] B) =
      ipull ((X).estimate i t u) (fun y => enc (B y))
  operation : ∀ t u i,
    ∀ a z g B, enc (eval (A.operation (src i) t u i a z g).plan r [] B) =
      localPull (trial G b i t u) ((slot G b i t u).read z g) ((X).repair i t u a z g) (fun y => enc (B y))
  root : ∀ t w u i,
    Exact e (A.root (dst i) t w u i).plan l (G.estimate b (mode i t w u) ())
  repair : ∀ t w u i,
    ∀ y, RecordMatch (G.trial (mode i t w u)) (G.estimate b (mode i t w u)) (G.raw b) eta
      (G.precision b) y e (A.repair (dst i) t w u i y)


theorem operational (A : Measurements G b p k l r) (fits : RecorderControllerLocal.Fits G b k)
    (law : Laws G b e A) (c : Fin ((S).componentsPred n+1)) :
    Operational G b e (assemble G b A fits) c where
  estimate j _ t u i hi := by
    have := source_cut c hi
    subst j
    exact law.estimate t u i
  operation j _ t u i hi := by
    have := source_cut c hi
    subst j
    exact law.operation t u i
  root j _ t w u i hi := by
    have := root_cut c hi
    subst j
    exact law.root t w u i
  repair j _ t w u i hi := by
    have := root_cut c hi
    subst j
    exact law.repair t w u i

end
end OwfCommit.RecorderControllerLocal
