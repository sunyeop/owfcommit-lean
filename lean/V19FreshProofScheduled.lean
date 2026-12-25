import V19FreshProofRead

/-! The scheduled root factory uses exactly the active repair, estimate,
power-of-two stopping range, and private bank handled by the sender plan. -/
namespace OwfCommit.V19FreshProofScheduled

open ClassicalInteraction Matrix NativeSenderOpening V19PublicKey V19FlowProofPlan
open V19HeavyWorkspaceSender V19RootRepairGate V19MotionProof V19GaugeProof V19FreshProofRead
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2500
set_option quotPrecheck false

attribute [local irreducible] V19Grid.schedule V19CommonPhysicalRoot.masks
  V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision
set_option allowUnsafeReducibility true in
attribute [local reducible] V19RootScheduledSetup.Parameters.setup V19FreshRootSetup.Setup.sender
  V19HeavyWorkspaceSender.retainedCircuit V19HeavyWorkspaceSender.circuit
  V19FreshRootSetup.Setup.prepare V19CommonPhysicalRoot.plan V19CommonPhysicalRoot.factory

open private OwfCommit.V19FreshRootSetup.slots from V19FreshRootSetup

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n a : ℕ)

abbrev count := OwfCommit.V19FreshRootSetup.slots I f n a

theorem stop_pow : 2 ^ Nat.clog 2 (count I f n a) = count I f n a := by
  change 2 ^ Nat.clog 2 (V19PublicModelSchedule.trials I f n a - 1 + 1) =
    V19PublicModelSchedule.trials I f n a - 1 + 1
  have h : 1 ≤ V19PublicModelSchedule.trials I f n a := Nat.succ_le_of_lt
    (by unfold V19PublicModelSchedule.trials V19PendingSelection.padded; positivity)
  rw [Nat.sub_add_cancel h]
  unfold V19PublicModelSchedule.trials V19PendingSelection.padded
  rw [Nat.clog_pow _ _ Nat.one_lt_two]

variable {I f n a} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (t : Transcript) (m : Message)
  (ctrl : G.circuit.Control)
  {p k l r w W : ℕ} [NeZero W]

local notation "W₀" => (count I f n a)
local notation "M₀" => (V19CommonPhysicalRoot.select I f G.circuit n i t m ctrl)
local notation "J₀" => (G.trial M₀)
local notation "E₀" => (V19RootTerminalEstimate.Label (G.precision b))
local notation "mem" => (retainedLayout (G.trial none) W₀ G.rootRef)
local notation "eta₀" => (V19PublicRepairSchedule.η (G.precision b)/2)

abbrev installedRoot :
    RecorderInstrument.Plan Unit E₀ (Bits (F.width n)) (mem).dim :=
  (G.setup b).sender.factory i t m ctrl

local notation "root" => (installedRoot G b i t m ctrl)

theorem installedRoot_eq :
    root = V19FreshProofBank.fresh J₀ W₀ G.rootRef (G.estimate b M₀) (G.raw b)
      eta₀ (G.precision b) G.rootReference := rfl

/-- Exact pull of the saved report through the installed root factory,
for arbitrary sender tests, with an identity on the retained bank. -/
theorem factory_exact (power : 2^w = W) (fit : w ≤ k)
    (L : Run (V19RootTerminalEstimate.Label (G.precision b)) (2^p) k l)
    (R : V19RootTerminalEstimate.Label (G.precision b) →
      Run (Option (Bits (F.width n))) (2^p) k r)
    (enough : W ≤ W₀) (e : Fin G.circuit.memory ↪ Fin (2^p))
    (hl : Exact e L.plan l (G.estimate b M₀ ()))
    (hr : ∀ y, RecordMatch J₀ (G.estimate b M₀) (G.raw b) eta₀ (G.precision b) y e (R y))
    (B : (Fin W → Option (Bits (F.width n))) → Operator (2^p)) :
    (mem).extend mem
      ((eval (live (F := F) (n := n) (p := p) (k := k) (l := l) (r := r)
        (w := w) (W := W) (E := E₀) power fit L R).plan
        (1+(W*(l+r)+l)) [] B).submatrix e e) =
      ipull ((root).liveStopped W)
        (fun z => (mem).extend mem
          ((B (V19RecorderInstrument.priorSlots (F := F) (n := n) some z)).submatrix e e)) :=
  live_exact (F := F) (n := n) (p := p) (k := k) (l := l) (r := r)
    (w := w) (W := W) (E := E₀) W₀ G.rootRef (G.estimate b M₀) (G.raw b) eta₀
    (G.precision b) G.rootReference power fit L R J₀ enough e hl hr B

end
end OwfCommit.V19FreshProofScheduled
