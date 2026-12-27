import OwfCommit.Extraction.CHV.ReadStability

/-! Propagate a conditional terminal synthesis error through the public
random tapes and the OWF challenge experiment. The gate machine and its
error envelope are chosen before the security length. -/
namespace OwfCommit.CHVGateAssembly

open Filter PublicHashKey OperationalPooledCHV ApproximateInverter
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {sign : Bool} {k : ℕ} {b : ℕ → ℕ} {C : ℕ → ℕ+} (X : Family I f sign k b C)
private abbrev grid := ProtocolGrid.schedule I.wire f
private abbrev Component (n : ℕ) := Fin ((grid (I := I) (f := f)).componentsPred n+1)
private abbrev Rep (n : ℕ) := Fin ((grid (I := I) (f := f)).repetitionsPred n+1)
open private OwfCommit.OperationalPooledCHV.contextCut from OwfCommit.Extraction.CHV.OperationalPooledCHV

abbrev Terminal := ∀ n normal (c : Component (I := I) (f := f) n) (j : Rep (I := I) (f := f) n),
  (X.endpoint n normal c j).decoded.Context → PMF (Option (Bits n))

/-- The physical terminal read, with the same partial decoder and no
heaviness or fingerprint filter on the measured output. -/
def ideal (prepare : CHVInverter.Prefix X) : Terminal X := fun n normal c j v =>
  let e := X.endpoint n normal c j
  CHVInverter.target (OwfCommit.OperationalPooledCHV.contextCut (normal := normal) c j) e.context (f n)
    (TreeSourceExtraction.fingerprints (d n) (b n)) e.readout v (prepare n normal c j v)

private def one (terminal : Terminal X) (n : ℕ) (c : Component (I := I) (f := f) n)
    (j : Rep (I := I) (f := f) n) (y : Bits (d n)) : PMF (Option (Bits n)) :=
  if normal : (grid (I := I) (f := f)).normal n = true then
    UniformInverterCost.challenge (d := d n)
      (OwfCommit.OperationalPooledCHV.contextCut (normal := normal) c j) (X.endpoint n normal c j).context
      (fun i s a => terminal n normal c j ⟨i,s,a⟩) y
  else PMF.pure none

def controller (terminal : Terminal X) : InverterLaw d := HeavyPooledInversion.pooled I f (one X terminal)

theorem ideal_law (prepare : CHVInverter.Prefix X) : controller X (ideal X prepare) = X.pooled := by
  apply congrArg (HeavyPooledInversion.pooled I f)
  funext n c j y
  by_cases h : (grid (I := I) (f := f)).normal n = true
  · simp only [one,Family.read,h,dite_true]
    apply CHVInverter.challenge_law
  · simp [one,Family.read,h,grid]

private theorem reflexive {A : Type} (p : PMF A) {ε : ℝ} (pos : 0 ≤ ε) : Close p p ε :=
  fun test => by simpa using pos

private theorem padded {A : Type} {N : ℕ} (abort : A) (p q : Fin N → PMF A) {ε : ℝ} (pos : 0 ≤ ε)
    (h : ∀ i, Close (p i) (q i) ε) :
    Close (PendingSelection.paddedTrial abort p) (PendingSelection.paddedTrial abort q) ε := by
  apply ApproximateInverter.bind
  intro i
  cases i with
  | none => exact reflexive _ pos
  | some i => exact h i

/-- Averaging over two copy selectors, a context and the independent seed
does not multiply terminal errors by the number of possible choices. -/
theorem controller_error (p q : Terminal X) (n : ℕ) (ε : ℝ) (pos : 0 ≤ ε)
    (h : ∀ normal c j v, Close (p n normal c j v) (q n normal c j v) ε) (y : Bits (d n)) :
    Close (controller X p n y) (controller X q n y) ε := by
  apply padded _ _ _ pos
  intro c
  apply padded _ _ _ pos
  intro j
  by_cases regular : (grid (I := I) (f := f)).normal n = true
  · simp only [one,regular,dite_true,UniformInverterCost.challenge]
    apply ApproximateInverter.bind
    intro i
    apply ApproximateInverter.bind
    intro seed
    exact h regular c j _
  · simp only [one,regular]
    exact reflexive _ pos

variable {M : ComputationModel d}

/-- A uniform implementation of the actual, potentially approximate
terminal circuits suffices. Only the conditional circuit error must be
bounded, on the inputs used at this length. -/
def implementation (prepare : CHVInverter.Prefix X) (actual : Terminal X) (machine : M.UniformQPT)
    (valid : M.run machine = controller X actual) (ε : ℕ → ℝ≥0∞) (small : Negligible ε)
    (localError : ∀ᶠ n in atTop, ∀ normal c j v, Close (ideal X prepare n normal c j v)
      (actual n normal c j v) (ε n).toReal) : Implementation M X.pooled where
  machine := machine
  error := ε
  negligible := small
  outputs := localError.mono fun n bound y => by
    rw [← ideal_law X prepare,valid]
    exact controller_error X _ _ n _ ENNReal.toReal_nonneg bound y

/-- An implemented prefix state and a synthesized terminal isometry. -/
structure Circuit {Y : Type} (D : NativeSourceInversion.DecodedFamily Y) where
  state : TerminalWitness.State (CHVControlledRead.Input D)
  normalized : ‖state‖ = 1
  terminal : TerminalWitness.State (CHVControlledRead.Input D) →ₗᵢ[ℂ]
    TerminalWitness.State (CHVControlledRead.Output D)

abbrev Circuits := ∀ n normal (c : Component (I := I) (f := f) n) (j : Rep (I := I) (f := f) n)
    (v : (X.endpoint n normal c j).decoded.Context), Circuit ((X.endpoint n normal c j).readout v).measured

def measured (gates : Circuits X) : Terminal X := fun n normal c j v =>
  let G := gates n normal c j v
  let D := ((X.endpoint n normal c j).readout v).measured
  CHVTerminalRead.proceed (CHVReadStability.implementedRun D G.terminal G.state)
    (fun p => PMF.pure (some p.1))

/-- Local vector-norm synthesis guarantees suffice for the OWF reduction.
The gate error is tested at the actual prepared input to the gate. -/
def ofGateError (prepare : CHVInverter.Prefix X) (gates : Circuits X) (machine : M.UniformQPT)
    (valid : M.run machine = controller X (measured X gates)) (ε : ℕ → ℝ≥0∞) (small : Negligible ε)
    (localNorm : ∀ᶠ n in atTop, ∀ normal c j v,
      let G := gates n normal c j v
      let P := prepare n normal c j v
      let D := ((X.endpoint n normal c j).readout v).measured
      2*(‖P.state-G.state‖+‖CHVControlledRead.controlled D G.state-G.terminal G.state‖) ≤ (ε n).toReal) :
    Implementation M X.pooled := implementation X prepare (measured X gates) machine valid ε small <|
  localNorm.mono fun n h normal c j v test => by
    let G := gates n normal c j v
    let P := prepare n normal c j v
    let D := ((X.endpoint n normal c j).readout v).measured
    exact (CHVReadStability.implemented_preimage_close D G.terminal Prod.fst P.state G.state
      P.normalized G.normalized test).trans (h normal c j v)

/-- The public reduction consumes the compiled terminal code even if the
machine's law differs from the ideal CHV law. -/
def programs {B : SenderSemantics} (a : B.Attack) {exponent : ℕ}
    (X : Family I f sign k (fun n => HeavyPooledBudget.bits (d := d) n exponent (C n)) C)
    (compiled : Implementation M X.pooled) (collision : F.Attack)
    (runs : ∀ᶠ n in atTop, ∀ normal, Nonempty (NativeAssembly.Run I f a collision (X.length n normal))) :
    NativeAssembly.Programs I f (M := model M) a sign k exponent C where
  family := X
  inverter := ⟨X.pooled,compiled⟩
  inverts := rfl
  collision := collision
  runs := runs

open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel

/-- Hardness is required only against the original uniform machines.
The lifted target reduction runs the original base-hash inverter. -/
def backend (I : Index F) (f : FunctionFamily d) (B : SenderSemantics)
    (honest : B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f))
    (targetHash : NativeTargetHash.ClassicalTargetReduction F M f)
    (hashWidth : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (C : ℕ → ℕ+) (growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ c*(n+1)^l)
    (compile : ∀ (a : B.Attack) (sign : Bool) (k exponent : ℕ),
      Nonempty (NativeAssembly.Programs I f (M := model M) a sign k exponent C)) :
    NativeAssembly.Backend I f (model M) B :=
  ⟨honest,ApproximateInverter.target targetHash,hashWidth,C,growth,compile⟩

theorem commitment {B : SenderSemantics} (hf : IsPostQuantumOWF M f)
    (S : NativeAssembly.Backend I f (model M) B) :
    B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f) ∧ PerfectlyCorrect (OwfCommit.PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.PublicModel.Protocol I f) ∧
      CollapseBinding B.execution (OwfCommit.PublicModel.Protocol I f) :=
  NativeAssembly.commitment I f ((owf_iff M f).mpr hf) S

theorem commitment_of_construction (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (NativeAssembly.Backend I f (model M) B)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,I,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨OwfCommit.PublicModel.Protocol I f,commitment hf S⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
theorem argument {K R} {B : SenderSemantics} (D : WitnessPreservingReduction K R) (hf : IsPostQuantumOWF M f)
    (S : NativeAssembly.Backend I f (model M) B) (U : ProverInstruments.Family R)
    (C : CircuitSoundness.Compilation D U B.execution (OwfCommit.PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (OwfCommit.PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (OwfCommit.PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  NativeAssembly.argument I f D ((owf_iff M f).mpr hf) S U C N backend honest

end
end OwfCommit.CHVGateAssembly
