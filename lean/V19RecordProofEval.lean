import V19RecordProofCells
import V19RecordProofCovers
import V19RecordProofCut
import V19RecordProofReached

/-! The two active site clocks are the exact cuts at which the native
recorder selects a prefix and a mask. -/
namespace OwfCommit.V19RecordProofGuard

open V19RecordProofLocal (Measurements assemble source_cut root_cut)
open V19RecordProofRestricted (Operational)
open V19RoutineProofTrace (record)
open V19StackProofCode (Word)
open V19HeavyPrefixWorkspace (tree)
open V19CommonPhysicalRoot (masks)
open V19RecordProofNative ( Routines Pieces slice trial slot stages)
open Matrix ClassicalInteraction V19RetainedWorkspace V19HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening V19HeavyWorkspaceSender
open V19FlowProofPlan V19ResponderProofLink V19RecordProofLink
open V19PublicKey V19RecordProofErase V19RecordProofDriver V19RecordProofSetup
open V19HeavyParentInstrument V19ResponderProofDriver
open V19MotionProof (Build Exact localPull ipull)
open V19GaugeProof (Run)
open V19FreshProofRead (RecordMatch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19PublicModel.positive from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "W" => (installed G b).W
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Copy" => Fin ((S).copies.count n)
local notation "H" => (V19PublicTheorem.protocol I.wire f).rounds n
local notation "E" => V19RootTerminalEstimate.Label (G.precision b)
local notation "Seeds" => 2^V19SourceExtraction.fingerprintBits (d n) b
local notation "Ctrl" => G.circuit.Control

variable {p k s m l r : ℕ} (P : Pieces G b p k s m l r)
variable (e : Fin G.circuit.memory ↪ Fin (2^p))
local notation "enc" => V19RecordProofSetup.inner G (slice e)


local instance : Fintype (X).Outcome := (X).finiteOutcome
local instance : Fintype (X).Estimate := (X).finiteEstimate

local notation "mode" => V19CommonPhysicalRoot.select I f G.circuit n
local notation "eta" => V19PublicRepairSchedule.η (G.precision b) / 2


local notation "src" => V19FreshParent.sourceCut I.wire f n h
local notation "dst" => V19PreKeyExecution.boundary S n

variable (ctrl : G.circuit.Control → Word) (L : ℕ) (A : Cells G b ctrl L p k l r)

attribute [local irreducible] V19Grid.schedule V19Abort.rule V19MotionProof.ipull V19MotionProof.localPull

structure Laws : Prop where
  estimate : ∀ (t : Short record L) (u : Short ctrl L) i,
    (t.val,u.val) ∈ tree G.circuit S n (V19Abort.rule I.wire f) (src i) →
    ∀ B, enc (eval (A.estimate t u i).plan l [] B) =
      ipull ((X).estimate i t.val u.val) (fun y => enc (B y))
  operation : ∀ (t : Short record L) (u : Short ctrl L) i,
    (t.val,u.val) ∈ tree G.circuit S n (V19Abort.rule I.wire f) (src i) →
    ∀ a z g B, enc (eval (A.operation t u i a z g).plan r [] B) =
      localPull (trial G b i t.val u.val) ((slot G b i t.val u.val).read z g)
        ((X).repair i t.val u.val a z g) (fun y => enc (B y))
  root : ∀ (t : Short record L) (w : Short id L) (u : Short ctrl L) i,
    (t.val,w.val,u.val) ∈ masks G.circuit S n (V19Abort.rule I.wire f) (dst i) →
    Exact e (A.root t w u i).plan l (G.estimate b (mode i t.val w.val u.val) ())
  repair : ∀ (t : Short record L) (w : Short id L) (u : Short ctrl L) i,
    (t.val,w.val,u.val) ∈ masks G.circuit S n (V19Abort.rule I.wire f) (dst i) →
    ∀ y, RecordMatch (G.trial (mode i t.val w.val u.val)) (G.estimate b (mode i t.val w.val u.val))
      (G.raw b) eta (G.precision b) y e (A.repair t w u i y)

theorem operational (small : (ctrl G.circuit.control).length ≤ 1)
    (fits : V19RecordProofLocal.Fits G b k) (cover : Covers G ctrl L)
    (law : Laws G b e ctrl L A) (c : Fin ((S).componentsPred n+1)) :
    Operational G b e (assemble G b (run G b ctrl L small A) fits) c where
  estimate j hj t u i hi reached := by
    obtain ⟨ht,hu⟩ := cover.tree j hj t u reached
    rw [← source_cut c hi] at reached
    have ht' : trace L t = ⟨t,ht⟩ := Subtype.ext (restore ht)
    have hu' : limit ctrl G.circuit.control small L u = ⟨u,hu⟩ := Subtype.ext (restore hu)
    dsimp only [assemble, V19RecordProofLocal.source, run]
    rw [ht',hu']
    exact law.estimate ⟨t,ht⟩ ⟨u,hu⟩ i reached
  operation j hj t u i hi reached := by
    obtain ⟨ht,hu⟩ := cover.tree j hj t u reached
    rw [← source_cut c hi] at reached
    have ht' : trace L t = ⟨t,ht⟩ := Subtype.ext (restore ht)
    have hu' : limit ctrl G.circuit.control small L u = ⟨u,hu⟩ := Subtype.ext (restore hu)
    dsimp only [assemble, V19RecordProofLocal.source, run]
    rw [ht',hu']
    exact law.operation ⟨t,ht⟩ ⟨u,hu⟩ i reached
  root j hj t w u i hi reached := by
    obtain ⟨ht,hw,hu⟩ := cover.packet j hj t w u reached
    rw [← root_cut c hi] at reached
    have ht' : trace L t = ⟨t,ht⟩ := Subtype.ext (restore ht)
    have hw' : message L w = ⟨w,hw⟩ := Subtype.ext (restore hw)
    have hu' : limit ctrl G.circuit.control small L u = ⟨u,hu⟩ := Subtype.ext (restore hu)
    dsimp only [assemble, V19RecordProofLocal.source, run]
    rw [ht',hw',hu']
    exact law.root ⟨t,ht⟩ ⟨w,hw⟩ ⟨u,hu⟩ i reached
  repair j hj t w u i hi reached := by
    obtain ⟨ht,hw,hu⟩ := cover.packet j hj t w u reached
    rw [← root_cut c hi] at reached
    have ht' : trace L t = ⟨t,ht⟩ := Subtype.ext (restore ht)
    have hw' : message L w = ⟨w,hw⟩ := Subtype.ext (restore hw)
    have hu' : limit ctrl G.circuit.control small L u = ⟨u,hu⟩ := Subtype.ext (restore hu)
    dsimp only [assemble, V19RecordProofLocal.source, run]
    rw [ht',hw',hu']
    exact law.repair ⟨t,ht⟩ ⟨w,hw⟩ ⟨u,hu⟩ i reached

end
end OwfCommit.V19RecordProofGuard
