import OwfCommit.Recording.Controller.Routines

/-! Instantiate one source clock with the actual installed estimator and
its measured repair. -/
namespace OwfCommit.RecorderControllerNative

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

private theorem restrict_match {Y Z : Type} [Fintype Y] [Fintype Z]
    {m D k : ℕ} (J : Instrument Y m) (rows r u v next : ℕ)
    (enc₀ : Operator D →ₗ[ℂ] Operator m) (K : Instrument Z (dim J rows r))
    (pick : Z → Bool) (R : Plan Bool D k) {t t' : ℕ}
    (e : v = next) (clock : t = t')
    (law : ∀ (A : Z → Operator (dim J rows r)) (B : Bool → Operator D),
      (∀ z, RepairOperation.Restricts J rows r v (A z) (enc₀ (B (pick z)))) →
      RepairOperation.Restricts J rows r u (ipull K A) (enc₀ (eval R t [] B))) :
    Match (RecorderControllerRetain.relation J rows r u enc₀)
      (RecorderControllerRetain.relation J rows r next enc₀) pick R t' K := by
  subst next t'
  exact law

attribute [local irreducible] ProtocolGrid.schedule SourceInstrument.instrument
  RawSource.withoutHeavy RepairOperation.ipull RepairOperation.Restricts

theorem pre (c : Fin ((S).componentsPred n+1)) (valid : Correct G b P e c)
    (j : ℕ) (hj : j < H) (t : Transcript) (u : Ctrl) (i : Copy)
    (hi : sourceSite (I := I) (f := f) (normal := h) c j = some i) :
    Match (rel G b (slice e) j) (rel G b (slice e) (j+1)) (fun y => y.2.2.2.isSome)
      (P.source j t u i).script.plan s (RecorderControllerPlan.source Q i t u) := by
  have law := RepairOperation.active I f (X).circuit n h (X).reflects sign (X).factory (X).blank a b
    (X).estimates (X).ref (X).reference (X).estimate (X).repair i t u (p := p) (k := k)
    (P.source j t u i) enc (P.source_fit j t u i) (valid.estimate j hj t u i hi)
    (valid.operation j hj t u i hi) (used := used G b j) (room G b j hj)
  exact restrict_match (outer G b) (HeavyBankSize.capacity I f n (Q).T)
    G.sourceRef (used G b j) (used G b j + (Q).T - 1) (used G b (j+1)) enc
    (RecorderControllerPlan.source Q i t u) (fun y => y.2.2.2.isSome) (P.source j t u i).script.plan
    (step G b j) (P.duration j t u i) law

end
end OwfCommit.RecorderControllerNative
