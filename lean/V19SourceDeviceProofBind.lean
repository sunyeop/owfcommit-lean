import V19EndLiftProofSource
import V19GaugeProofTransport
import V19FreshProofFine

/-! Compose the native parent, stopped root and fresh continuation.
The root report is ignored here, but its residual sender action is tested
against arbitrary, possibly non-diagonal observables. -/
namespace OwfCommit.V19SourceDeviceProof

open ClassicalInteraction Matrix V19FlowProofPlan V19MotionProof V19GaugeProof
open V19GaugeProof.Bank V19FreshProofRead
open V19HeavyWorkspaceSender (Layout)
open V19UniformEstimateRepair
open V19TrialDilation (forward init)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

open V19HeavyParentInstrument NativeSenderOpening V19PublicKey
open V19ResponderProofEmbed (Realizes realizes_constant)
open V19ResponderProofLocal (constant)
open V19EndLiftProofSource (bank zero root root_factor block block_up)
open private OwfCommit.V19HeavyPreparation.afterStop from V19HeavyPreparation

section Combine
variable {d D s t k : ℕ} {X Y Z : Type} [Fintype X] [Fintype Z]
    (e : Fin d ↪ Fin D)

def Discards (P : Run Y D k s) (J : Instrument X d) : Prop :=
  ∀ M : Operator D, (eval P.plan s [] (fun _ => M)).submatrix e e =
    ipull J (fun _ => M.submatrix e e)

theorem follow {J : Instrument X d} {K : Instrument Z d} {P : Run Y D k s} {Q : Run Z D k t}
    (hp : Discards e P J) (hq : Exact e Q.plan t K) :
    Exact e (V19GaugeProof.seq P (fun _ => Q)).plan (s+t)
      (OwfCommit.V19HeavyPreparation.afterStop J K) := by
  intro B
  rw [eval_seq,hp,hq]
  unfold OwfCommit.V19HeavyPreparation.afterStop
  rw [ipull_readout,ipull_keep]

theorem refine_trial {w : ℕ} {L : Layout d w} {J : Instrument X d} {K : Instrument X L.dim}
    {P : Plan X D k} (h : Factors L J K) (ok : Exact e P t J) :
    Factors L (V19FreshProofFine.fine P e t J ok) K := by
  intro B
  rw [V19FreshProofFine.fine_pull,h B]

end Combine

section Mask
variable {D k r s t : ℕ} {X Y : Type} [Fintype X] (C : Circuit)
    (P : Run (MaskRoute C) D k r)
    (S : Transcript → Message → C.Control → Run Y D k s)
    (Q : Transcript → Message → C.Control → Run X D k t) (abort : X)

def next : MaskRoute C → Run X D k (s+t)
  | none => idle abort
  | some (a,m,c) => V19GaugeProof.seq (S a m c) (fun _ => Q a m c)

def schedule : Run X D k (r+(s+t)) := V19GaugeProof.seq P (next C S Q abort)

theorem schedule_exact {e : Fin C.memory ↪ Fin D} {W : Program (MaskRoute C) C.memory}
    {Z : Type} [Fintype Z] {J : Transcript → Message → C.Control → Instrument Z C.memory}
    {K : Transcript → Message → C.Control → Instrument X C.memory}
    (h : Realizes e P.plan r W) (hs : ∀ a m c, Discards e (S a m c) (J a m c))
    (hq : ∀ a m c, Exact e (Q a m c).plan t (K a m c)) :
    let V := withTerminal (C := C) abort
      (fun a m c => OwfCommit.V19HeavyPreparation.afterStop (J a m c) (K a m c)) W
    Exact e (schedule C P S Q abort).plan (r+(s+t)) (RecorderMarginals.readout V.instrument V.report) := by
  let post := fun a m c => OwfCommit.V19HeavyPreparation.afterStop (J a m c) (K a m c)
  let Z₀ := withTerminal (C := C) abort post W
  have q : Realizes e (schedule C P S Q abort).plan (r+(s+t)) Z₀ := by
    refine V19ResponderProofEmbed.Realizes.bind (s := s+t)
      (Q := fun x => (next C S Q abort x).plan)
      (V := fun x : MaskRoute C => x.elim (Program.pure abort C.memory)
        (fun (a,m,c) => Program.ofInstrument (post a m c))) h ?_
    rintro (_ | ⟨a,m,c⟩)
    · exact realizes_constant abort
    · exact fun A => follow e (hs a m c) (hq a m c) A
  dsimp only
  intro A
  rw [ipull_readout]
  exact q A

end Mask

section Root
attribute [local irreducible] V19Grid.schedule V19CommonPhysicalRoot.masks
  V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision
  V19MotionProof.ipull RecorderInstrument.Plan.liveStopped

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
  (t : Transcript) (m : Message) (c : G.circuit.Control)
  {p k l r w : ℕ}

local notation "W₀" => V19FreshProofScheduled.count I f n a
local notation "M₀" => V19CommonPhysicalRoot.select I f G.circuit n i t m c
local notation "E₀" => V19RootTerminalEstimate.Label (G.precision b)

theorem stop (power : 2^w = W₀) (fit : w ≤ k)
    (L : Run E₀ (2^p) k l) (R : E₀ → Run (Option (Bits (F.width n))) (2^p) k r)
    (e : Fin G.circuit.memory ↪ Fin (2^p))
    (hl : Exact e L.plan l (G.estimate b M₀ ()))
    (hr : ∀ y, RecordMatch (G.trial M₀) (G.estimate b M₀) (G.raw b)
      (V19PublicRepairSchedule.η (G.precision b)/2) (G.precision b) y e (R y)) :
    Discards e (live (F := F) (n := n) power fit L R) (root G b i t m c) := by
  intro A
  have a₁ := V19FreshProofScheduled.factory_exact (p := p) (k := k) (l := l) (r := r)
    (w := w) (W := W₀) G b i t m c power fit L R le_rfl e hl hr (fun _ => A)
  have a₂ := root_factor G b i t m c (fun _ => A.submatrix e e)
  have both := congrArg (block (bank G) (zero G) (zero G)) (a₁.trans a₂)
  simpa only [show ∀ M, (bank G).extend (bank G) M = up (bank G) M from fun _ => rfl,block_up] using both

end Root
end
end OwfCommit.V19SourceDeviceProof
