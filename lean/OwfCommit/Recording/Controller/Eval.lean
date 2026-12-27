import OwfCommit.Recording.Controller.Cells
import OwfCommit.Recording.Controller.Covers
import OwfCommit.Recording.Controller.Cut
import OwfCommit.Recording.Controller.Reached

/-! The two active site clocks are the exact cuts at which the native
recorder selects a prefix and a mask. -/
namespace OwfCommit.RecorderControllerGuard

open RecorderControllerLocal (Measurements assemble source_cut root_cut)
open RecorderControllerRestricted (Operational)
open WordAlgorithmTrace (record)
open StackProgramCode (Word)
open HeavyPrefixWorkspace (tree)
open CommonPhysicalRoot (masks)
open RecorderControllerNative ( Routines Pieces slice trial slot stages)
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
set_option maxHeartbeats 1400000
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


local notation "src" => FreshParent.sourceCut I.wire f n h
local notation "dst" => PreKeyExecution.boundary S n

variable (ctrl : G.circuit.Control → Word) (L : ℕ) (A : Cells G b ctrl L p k l r)

attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule RepairOperation.ipull RepairOperation.localPull

structure Laws : Prop where
  estimate : ∀ (t : Short record L) (u : Short ctrl L) i,
    (t.val,u.val) ∈ tree G.circuit S n (ExchangeGrammar.rule I.wire f) (src i) →
    ∀ B, enc (eval (A.estimate t u i).plan l [] B) =
      ipull ((X).estimate i t.val u.val) (fun y => enc (B y))
  operation : ∀ (t : Short record L) (u : Short ctrl L) i,
    (t.val,u.val) ∈ tree G.circuit S n (ExchangeGrammar.rule I.wire f) (src i) →
    ∀ a z g B, enc (eval (A.operation t u i a z g).plan r [] B) =
      localPull (trial G b i t.val u.val) ((slot G b i t.val u.val).read z g)
        ((X).repair i t.val u.val a z g) (fun y => enc (B y))
  root : ∀ (t : Short record L) (w : Short id L) (u : Short ctrl L) i,
    (t.val,w.val,u.val) ∈ masks G.circuit S n (ExchangeGrammar.rule I.wire f) (dst i) →
    Exact e (A.root t w u i).plan l (G.estimate b (mode i t.val w.val u.val) ())
  repair : ∀ (t : Short record L) (w : Short id L) (u : Short ctrl L) i,
    (t.val,w.val,u.val) ∈ masks G.circuit S n (ExchangeGrammar.rule I.wire f) (dst i) →
    ∀ y, RecordMatch (G.trial (mode i t.val w.val u.val)) (G.estimate b (mode i t.val w.val u.val))
      (G.raw b) eta (G.precision b) y e (A.repair t w u i y)

theorem operational (small : (ctrl G.circuit.control).length ≤ 1)
    (fits : RecorderControllerLocal.Fits G b k) (cover : Covers G ctrl L)
    (law : Laws G b e ctrl L A) (c : Fin ((S).componentsPred n+1)) :
    Operational G b e (assemble G b (run G b ctrl L small A) fits) c where
  estimate j hj t u i hi reached := by
    obtain ⟨ht,hu⟩ := cover.tree j hj t u reached
    rw [← source_cut c hi] at reached
    have ht' : trace L t = ⟨t,ht⟩ := Subtype.ext (restore ht)
    have hu' : limit ctrl G.circuit.control small L u = ⟨u,hu⟩ := Subtype.ext (restore hu)
    dsimp only [assemble, RecorderControllerLocal.source, run]
    rw [ht',hu']
    exact law.estimate ⟨t,ht⟩ ⟨u,hu⟩ i reached
  operation j hj t u i hi reached := by
    obtain ⟨ht,hu⟩ := cover.tree j hj t u reached
    rw [← source_cut c hi] at reached
    have ht' : trace L t = ⟨t,ht⟩ := Subtype.ext (restore ht)
    have hu' : limit ctrl G.circuit.control small L u = ⟨u,hu⟩ := Subtype.ext (restore hu)
    dsimp only [assemble, RecorderControllerLocal.source, run]
    rw [ht',hu']
    exact law.operation ⟨t,ht⟩ ⟨u,hu⟩ i reached
  root j hj t w u i hi reached := by
    obtain ⟨ht,hw,hu⟩ := cover.packet j hj t w u reached
    rw [← root_cut c hi] at reached
    have ht' : trace L t = ⟨t,ht⟩ := Subtype.ext (restore ht)
    have hw' : message L w = ⟨w,hw⟩ := Subtype.ext (restore hw)
    have hu' : limit ctrl G.circuit.control small L u = ⟨u,hu⟩ := Subtype.ext (restore hu)
    dsimp only [assemble, RecorderControllerLocal.source, run]
    rw [ht',hw',hu']
    exact law.root ⟨t,ht⟩ ⟨w,hw⟩ ⟨u,hu⟩ i reached
  repair j hj t w u i hi reached := by
    obtain ⟨ht,hw,hu⟩ := cover.packet j hj t w u reached
    rw [← root_cut c hi] at reached
    have ht' : trace L t = ⟨t,ht⟩ := Subtype.ext (restore ht)
    have hw' : message L w = ⟨w,hw⟩ := Subtype.ext (restore hw)
    have hu' : limit ctrl G.circuit.control small L u = ⟨u,hu⟩ := Subtype.ext (restore hu)
    dsimp only [assemble, RecorderControllerLocal.source, run]
    rw [ht',hw',hu']
    exact law.repair ⟨t,ht⟩ ⟨w,hw⟩ ⟨u,hu⟩ i reached

end
end OwfCommit.RecorderControllerGuard
