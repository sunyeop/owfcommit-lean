import OwfCommit.Arguments.OpeningDevices.Works
import OwfCommit.Recording.TrialWires.FinalVaried
import OwfCommit.Extraction.CandidateCheck.Native

/-! Recover the native endpoint on the padded sender wires and
package the uniform result for the whole family of post-IH tasks. -/
namespace OwfCommit.OpeningDevice

open PublicHashKey (Index)
open RecorderControllerSetup (rel)
open RecorderControllerNative (slice)
open TrialWireValid (start)
open ResponseSamplerLink (Final)
open HonestSuffixCode (Point point)
open SenderMachine (width)
open StackProgramCode (Word)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  PublicModelSchedule.trials RepairOperation.ipull

section Checks
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {A : SenderMachine.Program} {sign : Bool} {a : ℕ}
    {X : Type} {r n b L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))

variable {D} (F₀ : Factory D r u L)
  (H : Public D r u L) (S : Counts D r u)

variable {l g k : X → ℕ} (B : ∀ x, Needs F₀ x (l x) (g x) (k x))

attribute [local irreducible] TrialSubspace.Bank.Factors
  HeavyFreshTrial.fresh CommonPhysicalRoot.masks
  RootRepairGate.callback RootTerminalEstimate.estimateAt
  HeavyInstalledEstimate.estimateAt HeavySourceEstimate.estimator
  UniformEstimateRepair.repair UniformEstimateRepair.damage
  HeavyWorkspaceSender.instrument UniformEstimateCutoff.pairs
  HeavySourceEstimate.Native.sourceGuessEffect

section
variable (y : Query L)
local notation "R" => D y.x
local notation "Z" => (R).G
local notation "β₀" => b y.x
local notation "pad₀" => start (p := width A (n y.x)) rfl (l y.x) (g y.x)
local notation "table₀" => layout F₀ B y
local notation "ctx₀" => PMF.pure (0 : Fin 1)
local notation "answer" => CandidateCheck.endpoint Z β₀ (R).c (R).j ctx₀ 0
  (R).pick (R).tape y.val (R).target

theorem works :
    CandidateCheck.Works Z β₀ (R).c (R).j ctx₀ 0 (R).pick (R).tape y.val (R).target
      (slice pad₀) (table₀).scheme :=
  TrialWireFinalVaried.singleton Z β₀ (R).c (R).j (R).pick (R).tape y.val (R).target
    (table₀).build (table₀).pair pad₀ (table₀).fits (exact_meter F₀ B y)
    rfl (fun _ _ _ => rfl) rfl ⟨(table₀).score,(table₀).first,0,rfl⟩ rfl
    (slots F₀ B y)

theorem reached (step : ℕ)
    (lt : step < (PublicTheorem.protocol I.wire f).rounds (n y.x)) :
    Final (rel Z β₀ (slice pad₀) step)
      ((table₀).run (R).pick) (R).time answer :=
  CandidateCheck.ready Z β₀ (R).c (R).j ctx₀ 0 (R).pick (R).tape y.val (R).target
    _ (table₀).scheme step lt (works F₀ B y)
end

theorem verified (x : X) (q : Point) (short : (point q).length ≤ L x) (step : ℕ)
    (lt : step < (PublicTheorem.protocol I.wire f).rounds (n x)) :
    Final (rel (D x).G (b x) (slice (start (p := width A (n x)) rfl (l x) (g x))) step)
      (machine F₀ B x q) (D x).time
      (CandidateCheck.endpoint (D x).G (b x) (D x).c (D x).j (PMF.pure (0 : Fin 1)) 0
        (D x).pick (D x).tape q (D x).target) := by
  unfold machine dispatch
  rw [dite_eq_left short]
  exact reached F₀ B ⟨x,q,short⟩ step lt

include H S in
theorem Factory.prepare (factory : Factory D r u L) : Prepared D r u L := by
  refine ⟨Needs factory,common factory H S,?_⟩
  intro left right bits J G K bound
  exact ⟨machine factory bound,machine_bound factory bound,verified factory bound,
    machine_serves factory H S bound J G K⟩

end Checks

section Final

open LengthNormalization (Secure)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open RecorderControllerPhysical (bits)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {X : Type}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (n : X → ℕ) {r L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f a.sender a.orientation a.bindingExponent (n x) (bits d q a n x))
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    (H : Public D r u L) (tiny : Tiny D L)

include hf C W H tiny in
theorem prepare : Prepared D r u L :=
  Factory.prepare H (parameters_count I f q a n D C W H)
    (registered I f q a n D hf C W H tiny).some

end Final

end
end OwfCommit.OpeningDevice
