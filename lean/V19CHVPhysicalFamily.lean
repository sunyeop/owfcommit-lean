import V19CHVNativeEndpoint
import V19FixedCHVGate

/-! Compile the actual retained CHV calls under the fixed public selector.
The comparison is made on their physical inputs and decoded outputs. -/
namespace OwfCommit.V19CHVPhysicalFamily

open Filter V19PublicKey
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false

open private OwfCommit.V19FixedCHVFamily.bits from V19FixedCHVFamily
open private OwfCommit.V19FixedCHVGate.one from V19FixedCHVGate
open private OwfCommit.V19OperationalPooledCHV.contextCut from V19OperationalPooledCHV

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

private abbrev grid (I : Index F) (f : FunctionFamily d) := V19Grid.schedule I.wire f
private abbrev Component (I : Index F) (f : FunctionFamily d) (n : ℕ) :=
  Fin ((grid I f).componentsPred n + 1)
private abbrev Repetition (I : Index F) (f : FunctionFamily d) (n : ℕ) :=
  Fin ((grid I f).repetitionsPred n + 1)

section Local

variable {I : Index F} {f : FunctionFamily d} {n : ℕ} {h : (grid I f).normal n = true}
  {sign : Bool} {k b : ℕ} {X : V19OperationalPooledCHV.Native I f n h sign k b}
  {c : Component I f n} {j : Repetition I f n} (P : V19CHVNativeEndpoint.Procedure X c j)

private abbrev Context :=
  (V19SourceExtraction.schedule (d := d n)
    (OwfCommit.V19OperationalPooledCHV.contextCut (normal := h) c j) P.context).Context

local notation "input₀" => (V19CHVSourceInput.selectedInitial X c j)
local notation "norm₀" => (V19CHVSourceInput.selectedInitial_unit X c j)

variable (v : Context P)

private abbrev LocalSynthesis := V19CHVRetainedCall.Synthesis (P.call v) input₀ norm₀

private def localIdeal := V19CHVRetainedCall.run (P.call v) input₀ norm₀

variable (G : LocalSynthesis P v)

private def localActual := V19CHVRetainedCall.actual (P.call v) input₀ norm₀ G
private def localError := V19CHVRetainedCall.error (P.call v) input₀ norm₀ G

private theorem localClose : V19ApproximateInverter.Close (localIdeal P v) (localActual P v G)
    (localError P v G) :=
  V19CHVRetainedCall.close (P.call v) input₀ norm₀ G

private theorem localIdeal_eq (constant : ℕ+) (ε : ℝ) (chv : P.Extracts constant ε) :
    localIdeal P v = (P.endpoint constant ε chv).decoded.extract v :=
  V19CHVRetainedCall.run_law (P.call v) input₀ norm₀ (P.products v)

end Local

/-- One procedure per genuine copy, with the external extraction estimate
on that very procedure at the public accuracy. -/
structure Family (I : Index F) (f : FunctionFamily d) (sign : Bool) (k a : ℕ) (C : ℕ → ℕ+) where
  sender : ∀ n h, V19RootScheduledSetup.Parameters I f n h sign k
  procedure : ∀ n h (c : Component I f n) (j : Repetition I f n),
    let b := OwfCommit.V19FixedCHVFamily.bits d a C n
    V19CHVNativeEndpoint.Procedure (((sender n h).setup b).input b).native c j
  chv : ∀ n h c j, (procedure n h c j).Extracts (C n) (inversePower n a / 2)

variable {I : Index F} {f : FunctionFamily d} {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}

namespace Family

variable (S : Family I f sign k a C)

/-- Each endpoint is the readout of its own supplied physical procedure. -/
abbrev fixed : V19FixedCHVFamily.Family I f sign k a C where
  sender := S.sender
  endpoint n h c j := (S.procedure n h c j).endpoint (C n) (inversePower n a / 2) (S.chv n h c j)

/-- Synthesize both the retained prefix and the terminal read, using the
registers of the physical procedure at that copy and target. -/
abbrev Synthesis := ∀ n h (c : Component I f n) (j : Repetition I f n)
    (v : Context (S.procedure n h c j)), LocalSynthesis (S.procedure n h c j) v

private def ideal : V19FixedCHVGate.Terminal S.fixed := fun n h c j v =>
  localIdeal (S.procedure n h c j) v

def compiled (gates : Synthesis S) : V19FixedCHVGate.Terminal S.fixed := fun n h c j v =>
  localActual (S.procedure n h c j) v (gates n h c j v)

variable (n : ℕ) (h : (grid I f).normal n = true) (c : Component I f n) (j : Repetition I f n)

private theorem ideal_atom (v : (S.fixed.endpoint n h c j).decoded.Context) :
    ideal S n h c j v = (S.fixed.endpoint n h c j).decoded.extract v :=
  localIdeal_eq (S.procedure n h c j) v (C n) (inversePower n a / 2) (S.chv n h c j)

/-- The ideal physical call followed by the public selectors gives the
same complete law as the fixed family's native inverter. -/
theorem controller_law : V19FixedCHVGate.controller S.fixed (ideal S) = S.fixed.pooled := by
  apply congrArg (V19HeavyPooledInversion.pooled I f)
  funext n c j y
  by_cases h : (grid I f).normal n = true
  · simp only [OwfCommit.V19FixedCHVGate.one,V19FixedCHVFamily.Family.read,h,dite_true]
    simp only [ideal_atom]
    exact V19UniformInverterCost.challenge_family_eq
      (OwfCommit.V19OperationalPooledCHV.contextCut (normal := h) c j)
      (S.fixed.endpoint n h c j).context (f n)
      (V19SourceExtraction.fingerprints (d n) (S.fixed.width n))
      (S.fixed.endpoint n h c j).readout y
  · simp [OwfCommit.V19FixedCHVGate.one,V19FixedCHVFamily.Family.read,h]

def callError (gates : Synthesis S) (v : Context (S.procedure n h c j)) : ℝ :=
  localError (S.procedure n h c j) v (gates n h c j v)

private theorem call_close (gates : Synthesis S) (v : (S.fixed.endpoint n h c j).decoded.Context) :
    V19ApproximateInverter.Close (ideal S n h c j v) (S.compiled gates n h c j v)
      (S.callError n h c j gates v) :=
  localClose (S.procedure n h c j) v (gates n h c j v)

end Family

variable (S : Family I f sign k a C)

/-- One uniform machine runs the actual gate family. The accuracy bound
refers to the two norm errors at each physically prepared input. -/
structure Inverter (M : ComputationModel d) where
  gates : S.Synthesis
  machine : M.UniformQPT
  executes : M.run machine = V19FixedCHVGate.controller S.fixed (S.compiled gates)
  error : ℕ → ℝ≥0∞
  negligible : Negligible error
  accuracy : ∀ᶠ n in atTop, ∀ h c j v,
    S.callError n h c j gates v ≤ (error n).toReal

variable {S} {M : ComputationModel d}

/-- The same worst-case conditional error controls the padded mixture,
including abort and every decoded preimage test. -/
def Inverter.implementation (U : Inverter S M) : V19ApproximateInverter.Implementation M S.fixed.pooled where
  machine := U.machine
  error := U.error
  negligible := U.negligible
  outputs := U.accuracy.mono fun n bound y => by
    rw [← S.controller_law,U.executes]
    apply V19FixedCHVGate.controller_error S.fixed _ _ n _ ENNReal.toReal_nonneg
    intro h c j v test
    exact (S.call_close n h c j U.gates v test).trans (bound h c j v)

end
end OwfCommit.V19CHVPhysicalFamily
