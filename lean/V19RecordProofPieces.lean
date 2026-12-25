import V19RecordProofRoutines

/-! Instantiate one source clock with the actual installed estimator and
its measured repair. -/
namespace OwfCommit.V19RecordProofNative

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
set_option maxHeartbeats 650000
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

private theorem restrict_match {Y Z : Type} [Fintype Y] [Fintype Z]
    {m D k : ℕ} (J : Instrument Y m) (rows r u v next : ℕ)
    (enc₀ : Operator D →ₗ[ℂ] Operator m) (K : Instrument Z (dim J rows r))
    (pick : Z → Bool) (R : Plan Bool D k) {t t' : ℕ}
    (e : v = next) (clock : t = t')
    (law : ∀ (A : Z → Operator (dim J rows r)) (B : Bool → Operator D),
      (∀ z, V19MotionProof.Restricts J rows r v (A z) (enc₀ (B (pick z)))) →
      V19MotionProof.Restricts J rows r u (ipull K A) (enc₀ (eval R t [] B))) :
    Match (V19RecordProofRetain.relation J rows r u enc₀)
      (V19RecordProofRetain.relation J rows r next enc₀) pick R t' K := by
  subst next t'
  exact law

attribute [local irreducible] V19Grid.schedule V19SourceInstrument.instrument
  V19RawSource.withoutHeavy V19MotionProof.ipull V19MotionProof.Restricts

theorem pre (c : Fin ((S).componentsPred n+1)) (valid : Correct G b P e c)
    (j : ℕ) (hj : j < H) (t : Transcript) (u : Ctrl) (i : Copy)
    (hi : sourceSite (I := I) (f := f) (normal := h) c j = some i) :
    Match (rel G b (slice e) j) (rel G b (slice e) (j+1)) (fun y => y.2.2.2.isSome)
      (P.source j t u i).script.plan s (V19RecordProofPlan.source Q i t u) := by
  have law := V19MotionProof.active I f (X).circuit n h (X).reflects sign (X).factory (X).blank a b
    (X).estimates (X).ref (X).reference (X).estimate (X).repair i t u (p := p) (k := k)
    (P.source j t u i) enc (P.source_fit j t u i) (valid.estimate j hj t u i hi)
    (valid.operation j hj t u i hi) (used := used G b j) (room G b j hj)
  exact restrict_match (outer G b) (V19HeavyBankSize.capacity I f n (Q).T)
    G.sourceRef (used G b j) (used G b j + (Q).T - 1) (used G b (j+1)) enc
    (V19RecordProofPlan.source Q i t u) (fun y => y.2.2.2.isSome) (P.source j t u i).script.plan
    (step G b j) (P.duration j t u i) law

end
end OwfCommit.V19RecordProofNative
