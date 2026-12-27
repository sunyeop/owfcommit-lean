import OwfCommit.Simulation.SimulatorTapeRealization

/-! Canonical recorded dilation of the simulator's literal guess and rank
tape. The layout used by the gate backend reads the same native branch. -/
namespace OwfCommit.SZKSimulatorDilation

open ClassicalInteraction HamiltonianProtocol Matrix VerifiedSimulation GuessCircuitCost
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.InstrumentComposition.pathIndex from OwfCommit.Quantum.InstrumentComposition
open private OwfCommit.SimulatorTapeRealization.conditional from OwfCommit.Simulation.SimulatorTapeRealization
open private OwfCommit.InstrumentDilation.project OwfCommit.InstrumentDilation.selected_slice
  from OwfCommit.Quantum.InstrumentDilation

section Instrument

variable {d : ℕ}

/-- The backend's physical layout using the instrument's blank record,
outcome bit and discard channel. -/
def instrumentLayout (I : Instrument Bool d) : Layout d where
  workspace := InstrumentDilation.workspace I
  zero := InstrumentDilation.blank I
  matchFlag := (InstrumentDilation.circuit I).matchFlag
  finish := OutputChannel.discard d (InstrumentDilation.workspace I)

theorem instrumentLayout_circuit (I : Instrument Bool d)
    (U : unitaryGroup (Fin (d * InstrumentDilation.workspace I)) ℂ) :
    (instrumentLayout I).circuit U = InstrumentDilation.ofUnitary I U := rfl

theorem readMatch_embed (I : Instrument Bool d) {r : ℕ} (ρ : JointOperator d r) :
    (instrumentLayout I).readMatch (InstrumentDilation.embed I) (jointToOperator ρ) =
      jointToOperator (I.branch true ρ) := by
  let U : unitaryGroup (Fin (d * (instrumentLayout I).workspace)) ℂ := InstrumentDilation.unitary I
  have init : U.val * (instrumentLayout I).zeroInput = InstrumentDilation.embed I :=
    InstrumentDilation.unitary_initialized I
  rw [← init,← Layout.circuit_matchedOutput]
  exact InstrumentDilation.circuit_matchedOutput I ρ

variable {A B : Type} [Fintype A] [Fintype B]

private def mixIndex (μ : PMF A) (next : A → Instrument B d) (out : B)
    (a : A) (k : Fin ((next a).rank out)) : Fin ((InstrumentComposition.mix μ next).rank out) :=
  OwfCommit.InstrumentComposition.pathIndex (InstrumentComposition.sample μ d) next out ⟨a,(0 : Fin 1),k⟩

private theorem mix_kraus (μ : PMF A) (next : A → Instrument B d) (out : B)
    (a : A) (k : Fin ((next a).rank out)) :
    (InstrumentComposition.mix μ next).kraus out (mixIndex μ next out a k) =
      (Real.sqrt (μ a).toReal : ℂ) • (next a).kraus out k := by
  let index := OwfCommit.InstrumentComposition.pathIndex (InstrumentComposition.sample μ d) next out
  let path : Σ a : A, Fin ((InstrumentComposition.sample μ d).rank a) × Fin ((next a).rank out) :=
    ⟨a,(0 : Fin 1),k⟩
  change (next (index.symm (index path)).1).kraus out (index.symm (index path)).2.2 *
    (InstrumentComposition.sample μ d).kraus (index.symm (index path)).1 (index.symm (index path)).2.1 = _
  rw [Equiv.symm_apply_apply]
  change (next a).kraus out k * ((Real.sqrt (μ a).toReal : ℂ) • (1 : Operator d)) = _
  rw [Matrix.mul_smul,Matrix.mul_one]

end Instrument

section Native

variable {A : NativePrograms} {P : BitProtocol} (V : A.Verifier) (J : Round)

local notation "R" => ((A.round V P J.n J.h J.graph J.d J.i).replies J.graph)
local notation "Tape" => Bits (J.n * PermutationTapeMachine.width J.h)

/-- One fixed guess bit and literal rank tape select the native finite
response program of this verifier round. -/
def conditioned (guess : Bool) (tape : Tape) : Instrument Bool J.d :=
  OwfCommit.SimulatorTapeRealization.conditional R J.graph guess
    (SimulatorTapeRealization.decodeTape J.h J.n tape)

def tapeInstrument : Instrument Bool J.d := SimulatorTapeRealization.instrument R J.graph

def layout : Layout J.d := instrumentLayout (tapeInstrument (P := P) V J)

def forwardUnitary : unitaryGroup (Fin (J.d * (layout (P := P) V J).workspace)) ℂ :=
  InstrumentDilation.unitary (tapeInstrument (P := P) V J)

theorem initialized : (forwardUnitary (P := P) V J).val * (layout (P := P) V J).zeroInput =
    InstrumentDilation.embed (tapeInstrument (P := P) V J) :=
  InstrumentDilation.unitary_initialized _

def recordIndex (out guess : Bool) (tape : Tape) (k : Fin ((conditioned (P := P) V J guess tape).rank out)) :
    Fin ((tapeInstrument (P := P) V J).rank out) :=
  mixIndex (PMF.uniformOfFintype Bool)
    (fun g => InstrumentComposition.mix (PMF.uniformOfFintype Tape) (conditioned (P := P) V J g))
    out guess (mixIndex (PMF.uniformOfFintype Tape) (conditioned (P := P) V J guess) out tape k)

def tapeAmplitude (guess : Bool) (tape : Tape) : ℂ :=
  (Real.sqrt ((PMF.uniformOfFintype Bool) guess).toReal : ℂ) *
    (Real.sqrt ((PMF.uniformOfFintype Tape) tape).toReal : ℂ)

theorem tape_kraus (out guess : Bool) (tape : Tape) (k : Fin ((conditioned (P := P) V J guess tape).rank out)) :
    (tapeInstrument (P := P) V J).kraus out (recordIndex (P := P) V J out guess tape k) =
      tapeAmplitude J guess tape • (conditioned (P := P) V J guess tape).kraus out k := by
  change (InstrumentComposition.mix (PMF.uniformOfFintype Bool)
    (fun g => InstrumentComposition.mix (PMF.uniformOfFintype Tape) (conditioned (P := P) V J g))).kraus
    out (recordIndex (P := P) V J out guess tape k) = _
  rw [recordIndex,mix_kraus,mix_kraus,smul_smul]
  rfl

/-- The matching projector keeps the true outcome of the native
conditional program, with the two independent sampling amplitudes. -/
theorem matchKraus (out guess : Bool) (tape : Tape) (k : Fin ((conditioned (P := P) V J guess tape).rank out)) :
    (layout (P := P) V J).matchKraus ((forwardUnitary (P := P) V J).val * (layout (P := P) V J).zeroInput)
      (InstrumentDilation.index (tapeInstrument (P := P) V J)
        (some ⟨out,recordIndex (P := P) V J out guess tape k⟩)) =
      if out then tapeAmplitude J guess tape • (conditioned (P := P) V J guess tape).kraus out k else 0 := by
  rw [initialized]
  let I := tapeInstrument (P := P) V J
  let path : InstrumentDilation.Record I := some ⟨out,recordIndex (P := P) V J out guess tape k⟩
  change (OutputChannel.discard J.d (InstrumentDilation.workspace I)).kraus (InstrumentDilation.index I path) *
    (OwfCommit.InstrumentDilation.project I * InstrumentDilation.embed I) = _
  rw [OwfCommit.InstrumentDilation.selected_slice I path]
  change (if out then I.kraus out (recordIndex (P := P) V J out guess tape k) else 0) = _
  rw [tape_kraus]

theorem readMatch_of_initialized (F : RewindCircuit.Rect J.d (J.d * (layout (P := P) V J).workspace))
    (ready : F = InstrumentDilation.embed (tapeInstrument (P := P) V J))
    {r : ℕ} (ρ : JointOperator J.d r) :
    (layout (P := P) V J).readMatch F (jointToOperator ρ) =
      jointToOperator ((J.instrument A P V).branch true ρ) := by
  rw [ready]
  change (instrumentLayout (tapeInstrument (P := P) V J)).readMatch
    (InstrumentDilation.embed (tapeInstrument (P := P) V J)) (jointToOperator ρ) = _
  rw [readMatch_embed]
  exact congrArg jointToOperator (SimulatorTapeRealization.branch R J.graph true ρ)

theorem canonical_readMatch {r : ℕ} (ρ : JointOperator J.d r) :
    (layout (P := P) V J).readMatch
      ((forwardUnitary (P := P) V J).val * (layout (P := P) V J).zeroInput) (jointToOperator ρ) =
      jointToOperator ((J.instrument A P V).branch true ρ) :=
  readMatch_of_initialized (P := P) V J _ (initialized (P := P) V J) ρ

/-- Decoding either outcome of the recorded tape state gives the native
branch, including the mismatch output. -/
theorem recover_tape (out : Bool) {r : ℕ} (ρ : JointOperator J.d r) :
    InstrumentDilation.recover (tapeInstrument (P := P) V J) out
      (InstrumentDilation.apply (tapeInstrument (P := P) V J) ρ) = (J.instrument A P V).branch out ρ := by
  rw [InstrumentDilation.recover_apply]
  exact SimulatorTapeRealization.branch R J.graph out ρ

end Native

/-- A canonical finite dilation of the tape-driven native simulator on
every round, with the original reference preserved. -/
def faithfulDilation (A : NativePrograms) : A.FaithfulDilation where
  round V P n h graph d i :=
    let J : Round := ⟨n,h,graph,d,i⟩
    (layout (P := P) V J).circuit (forwardUnitary (P := P) V J)
  matched V P n h graph d i _ ρ := by
    let J : Round := ⟨n,h,graph,d,i⟩
    exact ((layout (P := P) V J).circuit_matchedOutput (forwardUnitary (P := P) V J) (jointToOperator ρ)).trans
      (canonical_readMatch (P := P) V J ρ)

/-- The forward word's initialized action supplies the backend's exact
matched semantics, for arbitrary private and reference input. -/
theorem matched_semantics {A : NativePrograms} {P : BitProtocol}
    (action : ∀ (V : A.Verifier) (J : Round), Primitive P J (layout (P := P) V J).workspace →
      Operator (J.d * (layout (P := P) V J).workspace))
    (prepared : ∀ V J,
      interpret (action V J) ((forward P J.n J.h).map Sum.inl) * (layout (P := P) V J).zeroInput =
        InstrumentDilation.embed (tapeInstrument (P := P) V J)) :
    ∀ V J r (ρ : JointOperator J.d r),
      let L := layout (P := P) V J
      L.readMatch (interpret (action V J) ((forward P J.n J.h).map Sum.inl) * L.zeroInput)
        (jointToOperator ρ) = jointToOperator ((J.instrument A P V).branch true ρ) :=
  fun V J _ ρ => readMatch_of_initialized (P := P) V J _ (prepared V J) ρ

end
end OwfCommit.SZKSimulatorDilation
