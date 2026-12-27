import OwfCommit.Recording.RootCircuit.Scheduled
import OwfCommit.Recording.RootCircuit.Estimate
import OwfCommit.Recording.TrialSubspace.Slot

/-! Assemble the root read from its elementary measured words. The final
estimate, the estimation phase of each cycle, and the repair all use the
cutoff selected by the same installed public recorder. -/
namespace OwfCommit.RootCircuitActive

open ClassicalInteraction Matrix NativeSenderOpening PublicHashKey MeasuredProgramPlan
open HeavyWorkspaceSender RootRepairGate RepairOperation TrialSubspace
open RootCircuitRead RootCircuitScheduled RootCircuitEstimate
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Slot

variable {d D k : ℕ} {A E : Type} [Fintype A] [Fintype E]
  (J : Instrument (Option A) d) (est : Unit → Instrument E d) (value : E → ℝ)
  (tol : ℝ) (fuel : ℕ) (y : E) (e : Fin d ↪ Fin D)
  (u : Fin (RepairOperation.localDim J) ↪ Fin D)
  (v : Fin (RepairOperation.localDim (activeEstimate J est ())) ↪ Fin D)
  (C : Components (Option A) D k)

abbrev ValidAt :=
  Valid J (activeEstimate J est ()) (localRead J id)
    (fun x => decide (|value x - value y| ≤ tol)) e u v C

theorem slot_exact (H : ValidAt J est value tol y e u v C) :
    RecordMatch J est value tol fuel y e (recorded C fuel) :=
  recorded_exact J (activeEstimate J est ()) (localRead J id)
    (fun x => decide (|value x - value y| ≤ tol)) e u v C H fuel

end Slot

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n a : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript) (m : Message)
  (ctrl : G.circuit.Control)
  {p k s u q w W : ℕ} [NeZero W]

local notation "W₀" => (RootCircuitScheduled.count I f n a)
local notation "M₀" => (CommonPhysicalRoot.select I f G.circuit n i t m ctrl)
local notation "J₀" => (G.trial M₀)
local notation "I₀" => (activeEstimate J₀ (G.estimate b M₀) ())
local notation "T₀" => (gate G M₀)
local notation "E₀" => (RootTerminalEstimate.Label (G.precision b))
local notation "mem" => (retainedLayout (G.trial none) W₀ G.rootRef)
local notation "root" => (installedRoot G b i t m ctrl)
local notation "eta₀" => (PublicRepairSchedule.η (G.precision b)/2)
local notation "D₀" => (2^p)
local notation "l₀" => (u + (scoredTicks q (samples G b) + s))
local notation "r₀" => (duration (G.precision b))

variable (power : 2^w = W) (fit : w ≤ k) (prep : Run Unit (2^p) k u) (P Q : Run Bool (2^p) k q)
  (reset : Run Unit (2^p) k s)
  (C : RootTerminalEstimate.Label (G.precision b) →
    Components (Option (Bits (F.width n))) (2^p) k)

abbrev schedule : Run (Fin W → Option (Bits (F.width n))) D₀ k (1+(W*(l₀+r₀)+l₀)) :=
  live (F := F) (n := n) (w := w) (W := W) (k := k) (p := p) (l := l₀) (r := r₀) power fit
    (TrialSubspace.estimate prep P Q reset (samples G b))
    (fun y => recorded (C y) (G.precision b))

theorem schedule_exact (enough : W ≤ W₀) (e : Fin G.circuit.memory ↪ Fin D₀)
    (j : Fin (G.circuit.memory * (3*(T₀).workspace)) ↪ Fin D₀)
    (x : Fin (RepairOperation.localDim J₀) ↪ Fin D₀)
    (z : Fin (RepairOperation.localDim I₀) ↪ Fin D₀)
    (hp : Prepares e j (HeavySourceEstimate.Layout.J T₀) prep)
    (hP : Exact j P.plan q (testA T₀).instrument)
    (hQ : Exact j Q.plan q (testB T₀).instrument)
    (hr : Erases e j (StateRecoveryChannel.channel (HeavySourceEstimate.Layout.J T₀)
      (HeavySourceEstimate.Layout.J_iso T₀)) reset)
    (hc : ∀ y, ValidAt J₀ (G.estimate b M₀) (G.raw b) eta₀ y e x z (C y))
    (B : (Fin W → Option (Bits (F.width n))) → Operator D₀) :
    (mem).extend mem
      ((eval (schedule G b power fit prep P Q reset C).plan
        (1+(W*(l₀+r₀)+l₀)) [] B).submatrix e e) =
      ipull ((root).liveStopped W)
        (fun w => (mem).extend mem
          ((B (PreKeyInstrument.priorSlots (F := F) (n := n) some w)).submatrix e e)) :=
  factory_exact (p := p) (k := k) (l := l₀) (r := r₀) (w := w) G b i t m ctrl power fit
    (TrialSubspace.estimate prep P Q reset (samples G b))
    (fun y => recorded (C y) (G.precision b)) enough e
    (estimate_root G b M₀ e j prep P Q reset hp hP hQ hr)
    (fun y => slot_exact J₀ (G.estimate b M₀) (G.raw b) eta₀ (G.precision b) y e x z (C y) (hc y))
    B

end
end OwfCommit.RootCircuitActive
