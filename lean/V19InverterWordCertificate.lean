import V19UniformInverter
import V19MeasuredGateError

/-! Assemble the actual inverter certificate from operator-norm comparisons
on the emitted physical gates or blocks and the fixed terminal readout. -/
namespace OwfCommit.V19InverterWordCertificate

open Matrix ProverInstruments SimulatorCost V19UniformInverter V19InverterGateError
open V19InverterBornCode
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 350000

open private OwfCommit.V19UniformInverter.run_gram OwfCommit.V19UniformInverter.state_eq from V19UniformInverter

/-- The mixed-input trace-distance error of a unitary command is at most
twice its operator-norm approximation error. -/
def unitaryPair {w : ℕ} (U V : Operator w) (u : Uᴴ*U = 1) (v : Vᴴ*V = 1)
    (ε : ℝ) (close : ‖U-V‖ ≤ ε) : PairedChannel w w where
  ideal := unitaryChannel U u
  actual := unitaryChannel V v
  error := 2*ε
  nonneg := mul_nonneg (by norm_num) ((norm_nonneg _).trans close)
  localError ρ := by
    let ideal := evolve (unitaryChannel U u) ρ
    let actual := evolve (unitaryChannel V v) ρ
    have tv : (stateView ideal actual).traceDistance ≤ ENNReal.ofReal (2*ε) := by
      apply ReceiverViews.traceDistance_le_of_all_effects
      intro T pos comp
      rw [ReceiverViews.effectGap_eq_acceptanceDifference]
      change Operator w at T
      change ENNReal.ofReal |(T * (unitaryChannel U u).apply ρ.density).trace.re -
        (T * (unitaryChannel V v).apply ρ.density).trace.re| ≤ _
      rw [unitaryChannel_apply,unitaryChannel_apply]
      exact ENNReal.ofReal_le_ofReal (V19MeasuredGateError.isometry_error U V u v ε close ρ ⟨T,pos,comp⟩)
    change (stateView ideal actual).traceDistance.toReal ≤ 2*ε
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top tv).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) ((norm_nonneg _).trans close)))

def exactPair {w e : ℕ} (T : OutputChannel.Channel w e) : PairedChannel w e where
  ideal := T
  actual := T
  error := 0
  nonneg := le_rfl
  localError ρ := (distance_self (evolve T ρ)).le

private theorem stepGram {q : ℕ} (s : PhysicalStep q) : (step s)ᴴ * step s = 1 := by
  simpa only [run,Matrix.one_mul] using OwfCommit.V19UniformInverter.run_gram [s]

abbrev UnitaryAt (q : ℕ) := unitaryGroup (Fin (2^q)) ℂ

def gatePair {q : ℕ} (s : PhysicalStep q) (U : UnitaryAt q) : PairedChannel (2^q) (2^q) :=
  unitaryPair U.val (step s) (Unitary.coe_star_mul_self _) (stepGram s) _ le_rfl

@[simp] theorem gatePair_actual {q : ℕ} (s : PhysicalStep q) (U : UnitaryAt q) :
    (gatePair s U).actual = stepChannel s := rfl

@[simp] theorem gatePair_error {q : ℕ} (s : PhysicalStep q) (U : UnitaryAt q) :
    (gatePair s U).error = 2*‖U.val - step s‖ := rfl

/-- The ideal operations are supplied at the positions of the actual list.
Each actual wire address and direction bit is retained. -/
structure Gates (q : ℕ) where
  physical : List (PhysicalStep q)
  ideal : Fin physical.length → UnitaryAt q

namespace Gates

variable {q : ℕ} (W : Gates q)

def pairs : List (PairedChannel (2^q) (2^q)) :=
  List.ofFn fun i => gatePair (W.physical.get i) (W.ideal i)

@[simp] theorem pairs_length : W.pairs.length = W.physical.length := by simp [pairs]

theorem pairs_actual : W.pairs.map PairedChannel.actual = W.physical.map stepChannel := by
  rw [pairs, List.map_ofFn]
  have each : PairedChannel.actual ∘ (fun i => gatePair (W.physical.get i) (W.ideal i)) =
      stepChannel ∘ W.physical.get := funext fun _ => rfl
  rw [each, ← List.map_ofFn, List.ofFn_get]

theorem pairs_error_le {ε : ℝ} (norms : ∀ i, ‖(W.ideal i).val - step (W.physical.get i)‖ ≤ ε / 2) :
    ∀ g ∈ W.pairs, g.error ≤ ε := by
  intro g h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  rw [gatePair_error]
  linarith only [norms i]

def execution (R : Readout) (n : ℕ) : Execution (2^q) (Fintype.card (Option (Bits n))) where
  fresh := zeroState q
  word := W.pairs
  readout := exactPair (terminalChannel R n q)

theorem actualWord (R : Readout) (n : ℕ) : ActualWord R W.physical (W.execution R n) where
  fresh := rfl
  steps := W.pairs_actual
  terminal := rfl

end Gates

/-- Compare one ideal operation with an arbitrary synthesized physical word,
using the actual composed unitary of that word. -/
def wordPair {q : ℕ} (l : List (PhysicalStep q)) (U : UnitaryAt q) : PairedChannel (2^q) (2^q) :=
  unitaryPair U.val (run l) (Unitary.coe_star_mul_self _) (OwfCommit.V19UniformInverter.run_gram l) _ le_rfl

@[simp] theorem wordPair_error {q : ℕ} (l : List (PhysicalStep q)) (U : UnitaryAt q) :
    (wordPair l U).error = 2*‖U.val - run l‖ := rfl

theorem wordPair_substitution {G : GateSet} {q : ℕ}
    (S : V19SZKApproximateWord.Substitution G V19FiniteGateSet.gates (2^q))
    (l : List (Step G (2^q))) :
    (wordPair (S.decode l) (V19MeasuredGateError.wordUnitary l)).error ≤ 2*S.totalError l := by
  rw [wordPair_error]
  change 2*‖run l - run (S.decode l)‖ ≤ _
  rw [norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (S.run_error l) (by norm_num)

structure Block (q : ℕ) where
  physical : List (PhysicalStep q)
  ideal : UnitaryAt q

namespace Block

variable {q : ℕ}

def pair (B : Block q) : PairedChannel (2^q) (2^q) := wordPair B.physical B.ideal

theorem actualRun_blocks (blocks : List (Block q)) (ρ : State (2^q)) :
    actualRun (blocks.map pair) ρ = runState (blocks.flatMap Block.physical) ρ := by
  induction blocks generalizing ρ with
  | nil =>
    apply OwfCommit.V19UniformInverter.state_eq
    change ρ.density = (runState [] ρ).density
    simp [run]
  | cons B rest ih =>
    change actualRun (rest.map pair) (runState B.physical ρ) = runState (B.physical ++ rest.flatMap Block.physical) ρ
    rw [ih]
    apply OwfCommit.V19UniformInverter.state_eq
    rw [runState_density,runState_density,runState_density,run_append,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The analysis compares composed blocks while actual execution still runs
the full concatenated physical word and reads physical wires. -/
def execution (blocks : List (Block q)) (R : Readout) (n : ℕ) :
    Execution (2^q) (Fintype.card (Option (Bits n))) where
  fresh := zeroState q
  word := blocks.map pair
  readout := exactPair (terminalChannel R n q)

theorem basis_law (blocks : List (Block q)) (R : Readout) (n : ℕ) :
    basisLabels (execution blocks R n).actual = (born (blocks.flatMap Block.physical)).map (R.read n q) := by
  change basisLabels (evolve (terminalChannel R n q) (actualRun (blocks.map pair) (zeroState q))) = _
  rw [actualRun_blocks]
  exact labelChannel_law _ _

theorem distance_le (blocks : List (Block q)) (R : Readout) (n : ℕ) :
    distance (execution blocks R n).ideal (execution blocks R n).actual ≤
      (blocks.map fun b => 2*‖b.ideal.val - run b.physical‖).sum := by
  simpa only [Execution.error, execution, exactPair, zero_add, wordError, List.map_map,
    Function.comp_def, pair, wordPair_error] using (execution blocks R n).distance_le

end Block

section Compilation

open Filter V19PublicKey V19InverterValidExecution V19PooledInverterSynthesis
open NativeSenderOpening V19NativeCHVCompiler

/-- The successful interpreter result is compared as a typed physical list,
before any state evolution or output readout. -/
def Emitted {w : ℕ → ℕ} {q : ℕ} (Q : QuantumCode w) (n : ℕ) (input : Bits (w n))
    (l : List (PhysicalStep q)) : Prop :=
  ∃ (b : V19GateStream.Block) (width : b.qubits = q),
    Q.parsed n input = some b ∧ Q.layout.Fits n b.qubits ∧ castWord width (blockWord Q.mode b) = l

private theorem execute_cast {w : ℕ → ℕ} {q : ℕ} (Q : QuantumCode w) (n : ℕ) (input : Bits (w n))
    {b : V19GateStream.Block} (width : b.qubits = q) (h : Q.parsed n input = some b)
    (fit : Q.layout.Fits n b.qubits) :
    Q.execute n input = (born (castWord width (blockWord Q.mode b))).map (Q.layout.read n q) := by
  subst q
  exact Q.execute_valid n input h fit

theorem Emitted.output {w : ℕ → ℕ} {q : ℕ} {Q : QuantumCode w} {n : ℕ} {input : Bits (w n)}
    {l : List (PhysicalStep q)} (H : Emitted Q n input l) :
    Q.execute n input = (born l).map (Q.layout.read n q) := by
  obtain ⟨b,width,parsed,fit,eq⟩ := H
  rw [← eq]
  exact execute_cast Q n input width parsed fit

theorem Emitted.length_le {w : ℕ → ℕ} {q : ℕ} {Q : QuantumCode w} {n : ℕ} {input : Bits (w n)}
    {l : List (PhysicalStep q)} (H : Emitted Q n input l) : l.length ≤ 3*Q.machine.fuel n := by
  obtain ⟨b,width,parsed,_,eq⟩ := H
  have len : l.length = (blockWord Q.mode b).length := by rw [← eq]; cases width; rfl
  have h := blockWord_length_le Q.mode b
  have hb := Q.parsed_size n input parsed
  omega

def gateDegree {w : ℕ → ℕ} (Q : QuantumCode w) := Q.machine.degree+1

theorem Emitted.count_le {w : ℕ → ℕ} {q : ℕ} {Q : QuantumCode w} {n : ℕ} {input : Bits (w n)}
    {l : List (PhysicalStep q)} (H : Emitted Q n input l) (large : 3*Q.machine.coefficient ≤ n) :
    l.length+1 ≤ (n+1)^gateDegree Q := by
  have pos : 1 ≤ (n+1)^Q.machine.degree := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 3*Q.machine.fuel n+1 := Nat.succ_le_succ H.length_le
    _ ≤ (3*Q.machine.coefficient+1)*(n+1)^Q.machine.degree := by
      rw [V19UniformWordMachine.Machine.fuel, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
      exact Nat.add_le_add_left pos _
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.succ_le_succ large)).trans_eq (by
      rw [gateDegree,pow_succ,Nat.mul_comm])

/-- The ideal candidate law refers to the same physical basis reader used
for the actual execution. The terminal channel simply records that law. -/
def idealCandidates {q : ℕ} (pairs : List (PairedChannel (2^q) (2^q))) (R : Readout) (n : ℕ) :
    PMF (Option (Bits n)) :=
  (SourceStopExecution.Quantum.basis (idealRun pairs (zeroState q))).map (R.read n q)

private theorem ideal_record {q : ℕ} (pairs : List (PairedChannel (2^q) (2^q))) (R : Readout) (n : ℕ) :
    evolve (terminalChannel R n q) (idealRun pairs (zeroState q)) = register (idealCandidates pairs R n) :=
  OwfCommit.V19UniformInverter.state_eq (labelChannel_density _ _)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

/-- Per-copy bytecode emission and comparison data, with no channel-error
certificate. On a valid tape only the physical opcode list must match. -/
structure GatePrograms where
  quantum : ℕ → QuantumCode (fun n => d n + width I f n)
  qubits : ℕ → ℕ → ℕ
  gates : (precision n : ℕ) → Bits (d n) → Copy I f n → Gates (qubits precision n)
  emits : ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
    Emitted (quantum precision) n (tapeInput n (f n x) (encode I f n p)) (gates precision n (f n x) p).physical

namespace GatePrograms

variable {I f} (S : GatePrograms I f)

def programs : CopyPrograms I f where
  quantum := S.quantum
  qubits := S.qubits
  copy precision n y p := (S.gates precision n y p).execution (S.quantum precision).layout n
  emitted precision := by
    filter_upwards [S.emits precision] with n emits
    intro x p
    obtain ⟨b,w,parsed,fit,eq⟩ := emits x p
    refine ⟨b,w,parsed,fit,?_⟩
    rw [eq]
    exact (S.gates precision n (f n x) p).actualWord (S.quantum precision).layout n

/-- Retain only gate-matrix accuracy at the precision dictated by the
transducer's own fuel degree. -/
def NormBudget : Prop := ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
  let W := S.gates precision n (f n x) p
  ∀ i, ‖(W.ideal i).val - step (W.physical.get i)‖ ≤
    inversePower n (precision+gateDegree (S.quantum precision)) / 2

theorem localBudget (norms : S.NormBudget) : S.programs.LocalBudget := by
  intro precision
  let Q := S.quantum precision
  refine ⟨gateDegree Q,?_⟩
  filter_upwards [S.emits precision,norms precision,eventually_ge_atTop (3*Q.machine.coefficient)] with n emit h big
  intro x p
  let W := S.gates precision n (f n x) p
  have count := (emit x p).count_le big
  change W.pairs.length+1 ≤ (n+1)^gateDegree Q ∧
    (∀ g ∈ W.pairs, g.error ≤ inversePower n (precision+gateDegree Q)) ∧
    0 ≤ inversePower n (precision+gateDegree Q)
  rw [W.pairs_length]
  exact ⟨count,W.pairs_error_le (h x p), (V19PublicModelAsymptotic.inverse_pos ..).le⟩

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ) (u : J.Program) (sign : Bool) (k a : ℕ)

def IdealBasis : Prop := ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
  idealCandidates (S.gates precision n (f n x) p).pairs (S.quantum precision).layout n =
    (V19PooledInverterInstrument.native (V19InverterTapeTheorem.family J reflectionFor ideal u sign k a)).readAt
      n p.1 p.2 (f n x)

/-- Public gatewise endpoint. Its `toRaw` registers the original transducer
without changing the compiled circuit or candidate layout. -/
private def certificate (basis : S.IdealBasis J reflectionFor ideal u sign k a) (norms : S.NormBudget) :
    V19UniformInverter.Certificate I f J reflectionFor ideal u sign k a where
  programs := S.programs
  idealCopy precision := by
    filter_upwards [basis precision] with n h
    intro x p
    exact (ideal_record (S.gates precision n (f n x) p).pairs (S.quantum precision).layout n).trans
      (congrArg register (h x p))
  localBudget := S.localBudget norms

end GatePrograms

/-- Composed-block alternative. A comparison block can contain a synthesized
subword of arbitrary length, including a single comparison for the whole
circuit. The bound on the number of blocks permits an empty whole word. -/
structure BlockPrograms where
  quantum : ℕ → QuantumCode (fun n => d n + width I f n)
  qubits : ℕ → ℕ → ℕ
  blocks : (precision n : ℕ) → Bits (d n) → Copy I f n → List (Block (qubits precision n))
  emits : ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
    let W := blocks precision n (f n x) p
    Emitted (quantum precision) n (tapeInput n (f n x) (encode I f n p)) (W.flatMap Block.physical) ∧
      W.length ≤ (W.flatMap Block.physical).length+1

namespace BlockPrograms

variable {I f} (S : BlockPrograms I f)

def blockDegree {w : ℕ → ℕ} (Q : QuantumCode w) := gateDegree Q + 1

def NormBudget : Prop := ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
  ∀ b ∈ S.blocks precision n (f n x) p,
    ‖b.ideal.val - run b.physical‖ ≤ inversePower n (precision+blockDegree (S.quantum precision)) / 2

/-- An explicit bound on the number of comparison blocks can give a smaller
precision overhead than the transducer's physical command count. -/
def BlockBudget : Prop := ∀ precision, ∃ degree : ℕ, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
  let W := S.blocks precision n (f n x) p
  W.length+1 ≤ (n+1)^degree ∧
    ∀ b ∈ W, ‖b.ideal.val - run b.physical‖ ≤ inversePower n (precision+degree) / 2

private theorem block_count {w : ℕ → ℕ} {q : ℕ} {Q : QuantumCode w} {n : ℕ} {input : Bits (w n)}
    (W : List (Block q)) (emits : Emitted Q n input (W.flatMap Block.physical))
    (count : W.length ≤ (W.flatMap Block.physical).length+1) (large : 3*Q.machine.coefficient ≤ n) (pos : 1 ≤ n) :
    W.length+1 ≤ (n+1)^blockDegree Q := by
  have h := emits.count_le large
  have atLeastOne : 1 ≤ (n+1)^gateDegree Q := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (n+1)^gateDegree Q + 1 := (Nat.succ_le_succ count).trans (Nat.succ_le_succ h)
    _ ≤ (n+1)^gateDegree Q * 2 := by rw [Nat.mul_two]; omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (by omega : 2 ≤ n+1)).trans_eq (by rw [blockDegree,pow_succ])

theorem blockBudget (norms : S.NormBudget) : S.BlockBudget := by
  intro precision
  let Q := S.quantum precision
  refine ⟨blockDegree Q,?_⟩
  filter_upwards [S.emits precision,norms precision,eventually_ge_atTop (3*Q.machine.coefficient),
    eventually_ge_atTop (1 : ℕ)] with n emits h large pos
  intro x p
  obtain ⟨parsed,shape⟩ := emits x p
  exact ⟨block_count _ parsed shape large pos,h x p⟩

def execution (precision n : ℕ) (y : Bits (d n)) (p : Copy I f n) :
    Execution (2^S.qubits precision n) (Fintype.card (Option (Bits n))) :=
  Block.execution (S.blocks precision n y p) (S.quantum precision).layout n

theorem actualCopy (precision : ℕ) : ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
    (S.quantum precision).execute n (tapeInput n (f n x) (encode I f n p)) =
      basisLabels (S.execution precision n (f n x) p).actual := by
  filter_upwards [S.emits precision] with n emitted
  intro x p
  exact (emitted x p).1.output.trans (Block.basis_law _ _ _).symm

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ) (u : J.Program) (sign : Bool) (k a : ℕ)

def IdealBasis : Prop := ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
  idealCandidates ((S.blocks precision n (f n x) p).map Block.pair) (S.quantum precision).layout n =
    (V19PooledInverterInstrument.native (V19InverterTapeTheorem.family J reflectionFor ideal u sign k a)).readAt
      n p.1 p.2 (f n x)

/-- Compare an arbitrary splitting into synthesized subwords, then register
the concatenated original physical word with the same final basis law. -/
private def toRawWithBlockBudget (basis : S.IdealBasis J reflectionFor ideal u sign k a) (norms : S.BlockBudget) :
    LocalCompilation I f J reflectionFor ideal
      (fun w => V19FairTapeMachine.original backend (fun n => d n+w n)) u sign k a where
  code precision := .call (S.quantum precision)
  workspace precision n := 2 ^ S.qubits precision n
  copy := S.execution
  actualCopy := S.actualCopy
  idealCopy precision := by
    filter_upwards [basis precision] with n h
    intro x p
    exact (ideal_record ((S.blocks precision n (f n x) p).map Block.pair) (S.quantum precision).layout n).trans
      (congrArg register (h x p))
  localBudget precision := by
    obtain ⟨degree,bound⟩ := norms precision
    refine ⟨degree,?_⟩
    filter_upwards [bound] with n h
    intro x p
    let W := S.blocks precision n (f n x) p
    obtain ⟨count,close⟩ := h x p
    change (W.map Block.pair).length+1 ≤ (n+1)^degree ∧
      (∀ g ∈ W.map Block.pair, g.error ≤ inversePower n (precision+degree)) ∧
      0 ≤ inversePower n (precision+degree)
    rw [List.length_map]
    refine ⟨count,?_, (V19PublicModelAsymptotic.inverse_pos ..).le⟩
    intro g hg
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
    change 2*‖b.ideal.val - run b.physical‖ ≤ _
    linarith only [close b hb]

private def toRaw (basis : S.IdealBasis J reflectionFor ideal u sign k a) (norms : S.NormBudget) :
    LocalCompilation I f J reflectionFor ideal
      (fun w => V19FairTapeMachine.original backend (fun n => d n+w n)) u sign k a :=
  S.toRawWithBlockBudget J reflectionFor ideal u sign k a basis (S.blockBudget norms)

end BlockPrograms

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ) (u : J.Program) (sign : Bool) (k a : ℕ)

/-- Either elementary gates or composed blocks can certify the same emitted
inverter program. Both use the exact physical candidate reader. -/
inductive Certificate where
  | gatewise (programs : GatePrograms I f)
      (basis : programs.IdealBasis J reflectionFor ideal u sign k a) (norms : programs.NormBudget)
  | blocks (programs : BlockPrograms I f)
      (basis : programs.IdealBasis J reflectionFor ideal u sign k a) (norms : programs.NormBudget)

variable {I f J reflectionFor ideal u sign k a} in
/-- Register either word certificate in the same raw fixed-alphabet model. -/
def Certificate.toRaw (C : Certificate I f J reflectionFor ideal u sign k a) :
    LocalCompilation I f J reflectionFor ideal
      (fun w => V19FairTapeMachine.original backend (fun n => d n+w n)) u sign k a :=
  match C with
  | .gatewise programs basis norms =>
    (programs.certificate J reflectionFor ideal u sign k a basis norms).toRaw
  | .blocks programs basis norms =>
    programs.toRaw J reflectionFor ideal u sign k a basis norms

end Compilation

end
end OwfCommit.V19InverterWordCertificate
