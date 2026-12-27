import OwfCommit.Recording.Controller.Family
import OwfCommit.Recording.ParentCircuit.Device

/-! Allocate the recorded root once for a family of public parent queries.
The input cap and the requested output width determine a lower bound on
the controller width before the root service is chosen. -/

namespace OwfCommit.ParentCircuitFamily
open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmRelease
open WordAlgorithmMul (times)
open WordAlgorithmSum (numEq)
open WordAlgorithmHistory (History)
open TargetReductionSchedule (Num)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter width)
open FairTapeMachine (WidthCode)
open LengthNormalization (Secure)
open RecorderControllerPhysical (sender bits elapsed)
open RootCircuitScheduled (count)
open ParentCircuit (limit)
open TrialSubspace (duration)
open ParentCircuitDevice (Ready)
open TerminalLiftSource (bank)
open HeavyFreshTrial (Opened)
open AdaptiveTrialData (Device Built Tagged)
open TrialSubspace.Bank (Factors)
open ResponseSamplerData (Access)
open ResponseSamplerView (View)
open ResponseSamplerLabel (Seed code read)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  RepairOperation.ipull HeavyFreshTrial.fresh CommonPhysicalRoot.masks
  RootRepairGate.callback RootTerminalEstimate.estimateAt
  RecorderInstrument.Plan.liveStopped TerminalLiftSource.trial

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {X : Type}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (n : X → ℕ) (h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true)
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {t : X → Transcript} {c u : X → Word} {r w : X → ℕ}
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    (H : Fits r u) (R : Num r u r) (N : Num r u n)
    (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c)

local notation "G₀" => (sender I f a n h)
local notation "b₀" => (bits d q a n)
local notation "a₀" => (fun _ : X => a.bindingExponent)

include hf C W H R N J

theorem prepare {L : X → ℕ} (cap : Num r u L) (Q : Num r u w) :
    ∃ j g k B : X → ℕ, Num r u j ∧ Num r u g ∧ Num r u k ∧ Num r u B ∧
      Num r u (fun x => count I f (n x) a.bindingExponent) ∧
      Num r u (elapsed I f q a n) ∧
      Num r u (fun x => duration ((G₀ x).precision (b₀ x))) ∧
      Ready hf C W a.sender h i a₀ L B w k ∧
      Nonempty (RecorderControllerRoot.Family G₀ (fun _ => id) L
        (RecorderControllerPhysical.slot a n j g) r u b₀ k (elapsed I f q a n)) := by
  have sizes := TargetReductionWidthsPublic.widths I f q a C W H N
  have counted : Num r u (fun x => count I f (n x) a.bindingExponent) := by
    apply numEq sizes.trials
    intro x
    exact (Nat.sub_add_cancel (show 1 ≤ PublicModelSchedule.trials I f (n x)
      a.bindingExponent from Nat.succ_le_of_lt (by
        unfold PublicModelSchedule.trials PendingSelection.padded
        positivity))).symm
  obtain ⟨B,m,bc,M,ready⟩ := ParentCircuitDevice.budget (h := h) (i := i)
    (a := a₀) hf C W a.sender H R N J (size H cap) counted Q
  obtain ⟨j,g,k,left,right,K,enough,root⟩ :=
    RecorderControllerPhysical.family I f q a n h L hf C W H R N cap M
  refine ⟨j,g,k,B,left,right,K,bc,counted,?_,?_,ready k enough,root⟩
  · exact plus H (times H (number H 12) (plus H sizes.pairs (number H 1))) (number H 7)
  · apply numEq (plus H (number H 9) (times H (number H 6) sizes.precision))
    exact fun x => (TrialSubspace.duration_eq ((G₀ x).precision (b₀ x))).symm

include T U

variable (tiny : ∀ x, limit a.sender I f (n x) (h x) (i x) (t x) (c x) ≤ 2^(n x))
include tiny

theorem build
    (code : ∀ x, Opened I f (n x) → Bits (w x)) (Q : Num r u w)
    (stop : Computes r u (fun x => List.ofFn (code x none)))
    (report : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (o : ∀ y, Opened I f (n (p y))), Access r u s v p → View I f s v (n ∘ p) o →
      Computes s v (fun y => List.ofFn (code (p y) (o y)))) :
    ∃ D : ∀ x, Device (width a.sender (n x)) (w x), Built r u D ∧ ∀ x,
      ∃ J, Factors (bank (G₀ x)) J
        (RecorderControllerNative.trial (G₀ x) (b₀ x) (i x) (t x) (c x)) ∧
        Tagged (D x) rfl J (code x) := by
  have cap := ParentCircuit.limit_code (f := f) (normal := h) (i := i)
    C W a.sender H N J T U
  obtain ⟨j,g,k,B,left,right,K,bc,counted,time,repair,ready,⟨root⟩⟩ :=
    prepare (i := i) I f q a n h hf C W H R N J cap Q
  exact ParentCircuitDevice.build (i := i) (t := t) (c := c) (h := h)
    (a := a₀) (sign := fun _ => a.orientation) (j := j) (g := g) (b := b₀)
    hf C W a.sender root (fun _ => le_rfl) tiny H R N J T U (literal H [a.orientation])
    K left right bc counted time repair ready code Q stop report

theorem label {padded : X → ℕ}
    {z : ∀ x, Fin (padded x)} {seed : ∀ x, Seed (d (n x)) (bits d q a n x)}
    (slot : Num r u (fun x => (z x).val))
    (seeds : Computes r u (fun x => List.ofFn ((basis _).symm (seed x)))) :
    ∃ D : ∀ x, Device (width a.sender (n x)) (ResponseSamplerLabel.width (n x) (b₀ x)),
      Built r u D ∧ ∀ x, ∃ J, Factors (bank (G₀ x)) J
        (RecorderControllerNative.trial (G₀ x) (b₀ x) (i x) (t x) (c x)) ∧
          Tagged (D x) rfl J (fun o => code (n x) (b₀ x)
            (read I f (n x) (b₀ x) (z x) (seed x) (some o))) := by
  have cap := ParentCircuit.limit_code (f := f) (normal := h) (i := i)
    C W a.sender H N J T U
  have bitsCode := (TargetReductionWidthsPublic.widths I f q a C W H N).fingerprint
  have Q := ResponseSamplerFingerprint.width H N bitsCode
  obtain ⟨j,g,k,B,left,right,K,bc,counted,time,repair,ready,⟨root⟩⟩ :=
    prepare (i := i) I f q a n h hf C W H R N J cap Q
  exact ParentCircuitDevice.label (i := i) (t := t) (c := c) (h := h)
    (z := z) (seed := seed) (a := a₀) (sign := fun _ => a.orientation)
    (j := j) (g := g) (b := b₀) hf C W a.sender root (fun _ => le_rfl) tiny
    H R N J T U (literal H [a.orientation]) K left right bc counted time repair ready
    bitsCode slot seeds

end
end OwfCommit.ParentCircuitFamily
