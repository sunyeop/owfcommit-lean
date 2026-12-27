import OwfCommit.Extraction.CHV.FixedCHVFamily
import OwfCommit.Extraction.CHV.GateAssembly

/-! Interpret a fixed-accuracy extractor's synthesized terminal gates
under the same public copy, context and seed draws as its ideal reader. -/
namespace OwfCommit.FixedCHVGate

open Filter PublicHashKey ApproximateInverter
open FixedCHVFamily (Family)
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.OperationalPooledCHV.contextCut from OwfCommit.Extraction.CHV.OperationalPooledCHV
open private OwfCommit.CHVGateAssembly.padded OwfCommit.CHVGateAssembly.reflexive from OwfCommit.Extraction.CHV.GateAssembly

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+} (S : Family I f sign k a C)

private abbrev grid := ProtocolGrid.schedule I.wire f
private abbrev Component (n : ℕ) := Fin ((grid (I := I) (f := f)).componentsPred n+1)
private abbrev Repetition (n : ℕ) := Fin ((grid (I := I) (f := f)).repetitionsPred n+1)

abbrev Terminal := ∀ n h (c : Component (I := I) (f := f) n) (j : Repetition (I := I) (f := f) n),
  (S.endpoint n h c j).decoded.Context → PMF (Option (Bits n))

/-- The ideal state has the law required by the fixed-accuracy endpoint's
physical CHV prefix. -/
abbrev Prefix := ∀ n h (c : Component (I := I) (f := f) n) (j : Repetition (I := I) (f := f) n)
    (v : (S.endpoint n h c j).decoded.Context), CHVControlledRead.Prepared ((S.endpoint n h c j).readout v).measured

abbrev Circuits := ∀ n h (c : Component (I := I) (f := f) n) (j : Repetition (I := I) (f := f) n)
    (v : (S.endpoint n h c j).decoded.Context), CHVGateAssembly.Circuit ((S.endpoint n h c j).readout v).measured

private def one (terminal : Terminal S) (n : ℕ) (c : Component (I := I) (f := f) n)
    (j : Repetition (I := I) (f := f) n) (y : Bits (d n)) : PMF (Option (Bits n)) :=
  if h : (grid (I := I) (f := f)).normal n = true then
    UniformInverterCost.challenge (d := d n)
      (OwfCommit.OperationalPooledCHV.contextCut (normal := h) c j) (S.endpoint n h c j).context
      (fun i s tag => terminal n h c j ⟨i,s,tag⟩) y
  else PMF.pure none

def controller (terminal : Terminal S) : InverterLaw d := HeavyPooledInversion.pooled I f (one S terminal)

private def ideal (prepare : Prefix S) : Terminal S := fun n h c j v =>
  let E := S.endpoint n h c j
  CHVInverter.target (OwfCommit.OperationalPooledCHV.contextCut (normal := h) c j) E.context (f n)
    (TreeSourceExtraction.fingerprints (d n) (S.width n)) E.readout v (prepare n h c j v)

private theorem ideal_law (prepare : Prefix S) : controller S (ideal S prepare) = S.pooled := by
  apply congrArg (HeavyPooledInversion.pooled I f)
  funext n c j y
  by_cases h : (grid (I := I) (f := f)).normal n = true
  · simp only [one,Family.read,h,dite_true]
    exact CHVInverter.challenge_law _ _ _ _ _ (prepare n h c j) y
  · simp [one,Family.read,h,grid]

def measured (gates : Circuits S) : Terminal S := fun n h c j v =>
  let G := gates n h c j v
  let D := ((S.endpoint n h c j).readout v).measured
  CHVTerminalRead.proceed (CHVReadStability.implementedRun D G.terminal G.state)
    (fun p => PMF.pure (some p.1))

/-- Padding, context and seed averaging preserve the conditional error
bound for any Boolean test on the decoder's output. -/
theorem controller_error (p q : Terminal S) (n : ℕ) (ε : ℝ) (pos : 0 ≤ ε)
    (close : ∀ h c j v, Close (p n h c j v) (q n h c j v) ε) (y : Bits (d n)) :
    Close (controller S p n y) (controller S q n y) ε := by
  apply OwfCommit.CHVGateAssembly.padded _ _ _ pos
  intro c
  apply OwfCommit.CHVGateAssembly.padded _ _ _ pos
  intro j
  by_cases h : (grid (I := I) (f := f)).normal n = true
  · simp only [one,h,dite_true,UniformInverterCost.challenge]
    apply ApproximateInverter.bind
    intro i
    apply ApproximateInverter.bind
    intro seed
    exact close h c j _
  · simp only [one,h]
    exact OwfCommit.CHVGateAssembly.reflexive _ pos

/-- One uniform machine implements the fixed-accuracy family. Its
conditional norm error is checked at the physically prepared input. -/
structure Inverter (M : ComputationModel d) where
  prepare : Prefix S
  gates : Circuits S
  machine : M.UniformQPT
  executes : M.run machine = controller S (measured S gates)
  error : ℕ → ℝ≥0∞
  negligible : Negligible error
  accuracy : ∀ᶠ n in atTop, ∀ h c j v,
    let G := gates n h c j v
    let P := prepare n h c j v
    let D := ((S.endpoint n h c j).readout v).measured
    2*(‖P.state-G.state‖+‖CHVControlledRead.controlled D G.state-G.terminal G.state‖) ≤ (error n).toReal

variable {S} {M : ComputationModel d}

/-- Synthesis errors remain negligible after the random copy selection,
the target controller and the actual decoding to a preimage or abort. -/
def Inverter.implementation (U : Inverter S M) : ApproximateInverter.Implementation M S.pooled where
  machine := U.machine
  error := U.error
  negligible := U.negligible
  outputs := U.accuracy.mono fun n bound y => by
    rw [← ideal_law S U.prepare,U.executes]
    apply controller_error S _ _ n _ ENNReal.toReal_nonneg
    intro h c j v test
    let G := U.gates n h c j v
    let P := U.prepare n h c j v
    let D := ((S.endpoint n h c j).readout v).measured
    exact (CHVReadStability.implemented_preimage_close D G.terminal Prod.fst P.state G.state
      P.normalized G.normalized test).trans (bound h c j v)

end
end OwfCommit.FixedCHVGate
