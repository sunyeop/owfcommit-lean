import OwfCommit.Machines.UniformWordMachine
import OwfCommit.Circuits.Gates.GateStream
import OwfCommit.OneWayness.FairTapeMachine
import OwfCommit.OneWayness.InverterGateError

/-!
# Uniform finite-gate inverters

A deterministic transducer reads the security parameter and the particular input image,
possibly with a random suffix. It writes a circuit over the fixed gate set. The circuit
starts on the all-zero state, and a final computational-basis measurement yields an
optional candidate preimage.

The worst-case time bound covers input preparation, circuit generation, parsing,
execution and readout. An explicitly generated circuit can depend on the image.
-/
namespace OwfCommit.UniformInverter

open Matrix ProverInstruments SourceStopExecution SimulatorCost PooledInverterSynthesis
open UniformWordMachine
open scoped ENNReal ComplexOrder
set_option quotPrecheck false
set_option maxHeartbeats 400000

abbrev PhysicalStep (q : ℕ) := Step FiniteGateSet.gates (2^q)

/-- The zero-terminated unary security parameter precedes the input bits.
For a taped invocation the suffix is part of the supplied input bits. -/
def inputWord {w : ℕ} (n : ℕ) (input : Bits w) : List Bool :=
  GateStream.unary n ++ List.ofFn input

@[simp] theorem inputWord_length {w : ℕ} (n : ℕ) (input : Bits w) :
    (inputWord n input).length = n+1+w := by
  simp [inputWord, GateStream.unary]
  omega

/-- Wire addresses of a success flag and the start of a contiguous candidate preimage. -/
structure Readout where
  flag : ℕ
  first : ℕ

/-- The flag and all `n` candidate qubits lie inside the register and the flag is disjoint
from the candidate. -/
def Readout.Fits (R : Readout) (n q : ℕ) : Prop :=
  R.flag < q ∧ R.first+n ≤ q ∧ (R.flag < R.first ∨ R.first+n ≤ R.flag)

instance (R : Readout) (n q : ℕ) : Decidable (R.Fits n q) := by unfold Readout.Fits; infer_instance

/-- Read the candidate in physical wire order when the layout fits and the measured flag is
set. Otherwise return `none`. -/
def Readout.read (R : Readout) (n q : ℕ) (j : Fin (2^q)) : Option (Bits n) :=
  if h : R.Fits n q then
    let bits := (FiniteGateSet.basis q).symm j
    if bits ⟨R.flag,h.1⟩ then
      some (fun i => bits ⟨R.first+i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h.2.1⟩)
    else none
  else none

theorem Readout.read_basis (R : Readout) {n q : ℕ} (h : R.Fits n q) (bits : Bits q) :
    R.read n q (FiniteGateSet.basis q bits) =
      if bits ⟨R.flag,h.1⟩ then
        some (fun i => bits ⟨R.first+i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h.2.1⟩)
      else none := by
  simp only [Readout.read, dite_eq_left h, Equiv.symm_apply_apply]

/-- A serialized block can represent a general circuit, or the three cached
generators in the two-phase rewind convention. -/
inductive Mode where
  | chronological
  | rewind
  deriving DecidableEq

/-- In chronological mode concatenate the three lists. Rewinding inserts the adjoint of the
forward circuit before the zero phase and repeats the forward circuit afterward. -/
def blockWord (mode : Mode) (b : GateStream.Block) : List (PhysicalStep b.qubits) :=
  match mode with
  | .chronological => b.forward ++ (b.matchPhase ++ b.zeroPhase)
  | .rewind =>
    let inverse := b.forward.reverse.map (fun s : PhysicalStep b.qubits => (s.1,!s.2))
    b.forward ++ (b.matchPhase ++ (inverse ++ (b.zeroPhase ++ b.forward)))

theorem blockWord_rewind (b : GateStream.Block) :
    blockWord .rewind b = b.forward ++ b.matchPhase ++ backward b.forward ++ b.zeroPhase ++ b.forward := by
  simp only [blockWord,backward,List.append_assoc]

theorem blockWord_length_le (mode : Mode) (b : GateStream.Block) :
    (blockWord mode b).length + b.qubits ≤ 3*b.size := by
  cases mode <;> simp only [blockWord,GateStream.Block.size,List.length_append,
    List.length_map,List.length_reverse] <;> omega

/-- The same generator, readout addresses and execution mode apply at every length. The
polynomial bound on `d` accounts for reading the input. -/
structure QuantumCode (d : ℕ → ℕ) where
  machine : Machine
  layout : Readout
  mode : Mode := .chronological
  inputPolynomial : Polynomial d

/-- A deterministic generator with polynomially bounded output width `d`. -/
structure ClassicalCode (d : ℕ → ℕ) where
  machine : Machine
  inputPolynomial : Polynomial d

/-- Interpret a successful run with the prescribed width as the output of the family. A
timeout or wrong output length gives the all-zero word. -/
def ClassicalCode.eval {d : ℕ → ℕ} (C : ClassicalCode d) (n : ℕ) (input : Bits n) : Bits (d n) :=
  match C.machine.run n (inputWord n input) with
  | none => fun _ => false
  | some r => if h : r.output.length = d n then
      fun j => r.output[j.val]'(h.symm ▸ j.isLt)
    else fun _ => false

theorem ClassicalCode.eval_valid {d : ℕ → ℕ} (C : ClassicalCode d) (n : ℕ) (input : Bits n)
    {r : Result} (h : C.machine.run n (inputWord n input) = some r) (size : r.output.length = d n) :
    List.ofFn (C.eval n input) = r.output := by
  simp only [ClassicalCode.eval, h, dite_eq_left size]
  exact (List.ofFn_congr size r.output.get).symm.trans (List.ofFn_get r.output)

/-- Run the generator and check its serialized circuit. Either timeout or a decoding failure
returns `none`. -/
def QuantumCode.parsed {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n)) : Option GateStream.Block :=
  (Q.machine.run n (inputWord n input)).bind (fun r => (GateStream.decodeMetered r.output).1)

theorem QuantumCode.parsed_of_output {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n))
    {r : Result} {b : GateStream.Block} (emitted : Q.machine.run n (inputWord n input) = some r)
    (decodes : GateStream.decode r.output = some b) : Q.parsed n input = some b := by
  simp [QuantumCode.parsed, emitted, GateStream.decodeMetered_fst, decodes]

/-- The generator clock bounds the sum of register width and stored gate count for every
successfully decoded block. -/
theorem QuantumCode.parsed_size {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n))
    {b : GateStream.Block} (parsed : Q.parsed n input = some b) : b.size ≤ Q.machine.fuel n := by
  obtain ⟨r,emitted,decodes⟩ := Option.bind_eq_some_iff.mp parsed
  rw [GateStream.decodeMetered_fst] at decodes
  have h := Q.machine.run_bounds emitted
  exact (GateStream.decode_size decodes).trans (h.1.trans h.2)

noncomputable section

open InverterGateError

def zeroBasis (q : ℕ) : Fin (2^q) := FiniteGateSet.basis q (fun _ => false)

def zeroState (q : ℕ) : State (2^q) where
  density := Matrix.diagonal fun i => if i = zeroBasis q then 1 else 0
  positive := Matrix.PosSemidef.diagonal (fun i => by split <;> simp)
  normalized := by simp [Matrix.trace_diagonal]

def unitaryChannel {w : ℕ} (U : Operator w) (hU : Uᴴ*U = 1) : OutputChannel.Channel w w where
  rank := 1
  kraus _ := U
  complete := by simp [hU]

theorem unitaryChannel_apply {w : ℕ} (U : Operator w) (hU : Uᴴ*U = 1) (ρ : Operator w) :
    (unitaryChannel U hU).apply ρ = U*ρ*Uᴴ := by
  change (∑ _ : Fin 1, U*ρ*Uᴴ) = U*ρ*Uᴴ
  simp

private theorem run_gram {G : GateSet} {w : ℕ} (l : List (Step G w)) : (run l)ᴴ * run l = 1 :=
  Unitary.coe_star_mul_self (⟨run l, Matrix.mem_unitaryGroup_iff.mpr (run_unitary l)⟩ : unitaryGroup (Fin w) ℂ)

def stepChannel {q : ℕ} (s : PhysicalStep q) : OutputChannel.Channel (2^q) (2^q) :=
  unitaryChannel (step s) (by simpa only [run,Matrix.one_mul] using run_gram [s])

def runState {q : ℕ} (l : List (PhysicalStep q)) (ρ : State (2^q)) : State (2^q) :=
  evolve (unitaryChannel (run l) (run_gram l)) ρ

@[simp] theorem runState_density {q : ℕ} (l : List (PhysicalStep q)) (ρ : State (2^q)) :
    (runState l ρ).density = run l * ρ.density * (run l)ᴴ :=
  unitaryChannel_apply _ _ _

/-- The computational-basis distribution after running the gate list on the all-zero input. -/
def born {q : ℕ} (l : List (PhysicalStep q)) : PMF (Fin (2^q)) :=
  SourceStopExecution.Quantum.basis (runState l (zeroState q))

theorem born_apply {q : ℕ} (l : List (PhysicalStep q)) (j : Fin (2^q)) :
    born l j = ENNReal.ofReal (‖run l j (zeroBasis q)‖ ^ 2) := by
  rw [born, SourceStopExecution.Quantum.basis_apply, runState_density, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (zeroBasis q) (Finset.mem_univ _)]
  · simp [zeroState, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ENNReal.ofReal_pow, norm_nonneg]
    rw [← Complex.ofReal_pow, Complex.ofReal_re, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [ofReal_norm]
  · intro a _ ha
    simp [zeroState, Matrix.mul_diagonal, ha]

def runBlock (mode : Mode) (R : Readout) (n : ℕ) (b : GateStream.Block) : PMF (Option (Bits n)) :=
  if R.Fits n b.qubits then (born (blockWord mode b)).map (R.read n b.qubits) else PMF.pure none

/-- Measure the generated circuit and apply the readout. Generation failure, an invalid
layout or an unset success flag gives `none`. -/
def QuantumCode.execute {d : ℕ → ℕ} (Q : QuantumCode d) : InverterLaw d := fun n input =>
  match Q.parsed n input with
  | none => PMF.pure none
  | some b => runBlock Q.mode Q.layout n b

theorem QuantumCode.execute_valid {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n))
    {b : GateStream.Block} (h : Q.parsed n input = some b) (fit : Q.layout.Fits n b.qubits) :
    Q.execute n input = (born (blockWord Q.mode b)).map (Q.layout.read n b.qubits) := by
  simp [QuantumCode.execute, h, runBlock, fit]

theorem QuantumCode.execute_invalid {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n))
    (h : Q.parsed n input = none) : Q.execute n input = PMF.pure none := by simp [QuantumCode.execute,h]

theorem QuantumCode.execute_narrow {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n))
    {b : GateStream.Block} (h : Q.parsed n input = some b) (bad : ¬ Q.layout.Fits n b.qubits) :
    Q.execute n input = PMF.pure none := by simp [QuantumCode.execute,h,runBlock,bad]

end

section Clock

open private OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.constant from OwfCommit.Trees.HonestTapeCost

/-- Meter the input, the transducer, the parser, and the physical circuit.
Three scans per emitted command suffice for list assembly and execution. -/
def QuantumCode.costOn {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n)) : ℕ :=
  (inputWord n input).length +
    match Q.machine.run n (inputWord n input) with
    | none => Q.machine.fuel n
    | some r =>
      let parsed := GateStream.decodeMetered r.output
      r.steps + parsed.2 + match parsed.1 with
        | none => 0
        | some b => if Q.layout.Fits n b.qubits then 3*(blockWord Q.mode b).length + b.qubits+n+1 else 0

/-- A bound independent of the input image. The quadratic term covers parsing even when the
output is malformed. -/
def QuantumCode.time {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) : ℕ :=
  (n+1 + d n) + (10*Q.machine.fuel n + 20*(Q.machine.fuel n+1)^2 + (n+1))

/-- Every input of the prescribed length satisfies the clock bound, including those on which
the generator or parser fails. -/
theorem QuantumCode.costOn_le {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n)) :
    Q.costOn n input ≤ Q.time n := by
  unfold QuantumCode.costOn QuantumCode.time
  rw [inputWord_length]
  cases emit : Q.machine.run n (inputWord n input) with
  | none =>
    change (n+1+d n) + Q.machine.fuel n ≤ _
    omega
  | some r =>
    have bounds := Q.machine.run_bounds emit
    have cost : (GateStream.decodeMetered r.output).2 ≤ 20*(Q.machine.fuel n+1)^2 :=
      (GateStream.decodeMetered_bound r.output).trans
        (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.succ_le_succ (bounds.1.trans bounds.2)) 2))
    dsimp only
    cases parsed : (GateStream.decodeMetered r.output).1 with
    | none =>
      change (n+1+d n) + (r.steps + (GateStream.decodeMetered r.output).2 + 0) ≤ _
      omega
    | some b =>
      have size := (GateStream.decode_size (GateStream.decodeMetered_fst r.output ▸ parsed)).trans
        (bounds.1.trans bounds.2)
      have gates := blockWord_length_le Q.mode b
      change (n+1+d n) + (r.steps + (GateStream.decodeMetered r.output).2 +
        (if Q.layout.Fits n b.qubits then 3*(blockWord Q.mode b).length + b.qubits+n+1 else 0)) ≤ _
      split <;> omega

theorem QuantumCode.runtime_polynomial {d : ℕ → ℕ} (Q : QuantumCode d) : Polynomial Q.time := by
  let add := @OwfCommit.HonestTapeCost.Poly.add
  let mul := @OwfCommit.HonestTapeCost.Poly.mul
  let constant := OwfCommit.HonestTapeCost.Poly.constant
  have fuel : Polynomial Q.machine.fuel := ⟨Q.machine.coefficient,Q.machine.degree,fun _ => le_rfl⟩
  have security : Polynomial (fun n => n+1) := ⟨1,1,by simp⟩
  have more := add fuel (constant 1)
  obtain ⟨c,k,h⟩ := add (add security Q.inputPolynomial)
      (add (add (mul (constant 10) fuel) (mul (constant 20) (mul more more))) security)
  exact ⟨c,k,fun n => by simpa only [QuantumCode.time,pow_two] using h n⟩

/-- Classical evaluation and quantum inversion before adding the option of independent fair
input bits. -/
noncomputable def backend : FairTapeMachine.Backend where
  Classical := ClassicalCode
  eval := ClassicalCode.eval
  Quantum := QuantumCode
  execute := QuantumCode.execute
  time := QuantumCode.time
  polynomial := QuantumCode.runtime_polynomial

end Clock

section ActualCopy

open InverterBornCode InverterGateError
open scoped Classical
noncomputable section

open private OwfCommit.InverterBornCode.axis OwfCommit.InverterBornCode.writeKraus
  OwfCommit.InverterBornCode.write_gram OwfCommit.InverterBornCode.write_entry from OwfCommit.OneWayness.InverterBornCode

/-- Measure directly in the numbered physical basis, then write the resulting
classical label into the analysis register for the existing inverter theorem. -/
def labelChannel {w : ℕ} {X : Type} [Fintype X] (read : Fin w → X) :
    OutputChannel.Channel w (Fintype.card X) where
  rank := w
  kraus := OwfCommit.InverterBornCode.writeKraus (OwfCommit.InverterBornCode.axis X ∘ read)
  complete := by
    ext i j : 1
    rw [Matrix.sum_apply]
    simp only [OwfCommit.InverterBornCode.write_gram]
    by_cases same : i = j
    · subst j; simp
    · have no (a : Fin w) : ¬ (i = a ∧ j = a) := fun h => same (h.1.trans h.2.symm)
      simp [no,same]

theorem labelChannel_density {w : ℕ} {X : Type} [Fintype X] (read : Fin w → X) (ρ : State w) :
    (labelChannel read).apply ρ.density = (register ((SourceStopExecution.Quantum.basis ρ).map read)).density := by
  let index := OwfCommit.InverterBornCode.axis X
  ext i j : 1
  change (∑ a, (OwfCommit.InverterBornCode.writeKraus (index ∘ read) a * ρ.density *
      (OwfCommit.InverterBornCode.writeKraus (index ∘ read) a)ᴴ)) i j = _
  simp only [Matrix.sum_apply, OwfCommit.InverterBornCode.write_entry, Function.comp_apply, register]
  by_cases same : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ => by split <;> simp [(SourceStopExecution.Quantum.basis ρ).apply_ne_top])]
    simp only [and_self, apply_ite ENNReal.toReal, ENNReal.toReal_zero, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro a _
    have he : i = index (read a) ↔ index.symm i = read a := by rw [Equiv.symm_apply_eq]
    rw [if_congr he rfl rfl]
    by_cases sameLabel : index.symm i = read a
    · rw [ite_eq_left sameLabel, ite_eq_left sameLabel, SourceStopExecution.Quantum.basis_apply]
      obtain ⟨pos,real⟩ := Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := a))
      rw [ENNReal.toReal_ofReal pos]
      exact Complex.ext (by simp) (by simp [real])
    · rw [ite_eq_right sameLabel, ite_eq_right sameLabel, Complex.ofReal_zero]
  · rw [Matrix.diagonal_apply_ne _ same]
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun h => same (h.1.trans h.2.symm))

private theorem state_eq {w : ℕ} {p q : State w} (h : p.density = q.density) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem labelChannel_law {w : ℕ} {X : Type} [Fintype X] (read : Fin w → X) (ρ : State w) :
    basisLabels (evolve (labelChannel read) ρ) = (SourceStopExecution.Quantum.basis ρ).map read := by
  have e : evolve (labelChannel read) ρ = register ((SourceStopExecution.Quantum.basis ρ).map read) :=
    state_eq (labelChannel_density read ρ)
  rw [e, register_basisLabels]

def terminalChannel (R : Readout) (n q : ℕ) : OutputChannel.Channel (2^q) (Fintype.card (Option (Bits n))) :=
  labelChannel (R.read n q)

private theorem runState_nil {q : ℕ} (ρ : State (2^q)) : runState [] ρ = ρ := by
  apply state_eq
  rw [runState_density, run, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

private theorem runState_cons {q : ℕ} (s : PhysicalStep q) (l : List (PhysicalStep q)) (ρ : State (2^q)) :
    runState (s::l) ρ = runState l (evolve (stepChannel s) ρ) := by
  apply state_eq
  rw [runState_density, runState_density]
  change _ = run l * (unitaryChannel (step s) _).apply ρ.density * (run l)ᴴ
  rw [unitaryChannel_apply, run, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem actualRun_word {q : ℕ} (paired : List (PairedChannel (2^q) (2^q))) (l : List (PhysicalStep q))
    (actualSteps : paired.map PairedChannel.actual = l.map stepChannel) (ρ : State (2^q)) :
    actualRun paired ρ = runState l ρ := by
  induction paired generalizing l ρ with
  | nil =>
    cases l with
    | nil => exact (runState_nil ρ).symm
    | cons s tail => simp at actualSteps
  | cons g tail ih =>
    cases l with
    | nil => simp at actualSteps
    | cons s rest =>
      obtain ⟨head,next⟩ := List.cons.inj (by simpa only [List.map_cons] using actualSteps)
      rw [actualRun, ih _ next, head, runState_cons]

/-- Source-side certificates compare raw interpreted operations. The final
candidate law is derived by executing those same operations on zero. -/
structure ActualWord {n q : ℕ} (R : Readout) (l : List (PhysicalStep q))
    (E : Execution (2^q) (Fintype.card (Option (Bits n)))) : Prop where
  fresh : E.fresh = zeroState q
  steps : E.word.map PairedChannel.actual = l.map stepChannel
  terminal : E.readout.actual = terminalChannel R n q

theorem ActualWord.law {n q : ℕ} {R : Readout} {l : List (PhysicalStep q)}
    {E : Execution (2^q) (Fintype.card (Option (Bits n)))} (A : ActualWord R l E) :
    basisLabels E.actual = (born l).map (R.read n q) := by
  unfold Execution.actual
  rw [A.terminal, actualRun_word _ _ A.steps, A.fresh]
  exact labelChannel_law _ _

theorem QuantumCode.actualCopy_of_word {d : ℕ → ℕ} (Q : QuantumCode d) (n : ℕ) (input : Bits (d n))
    {b : GateStream.Block} (h : Q.parsed n input = some b) (fit : Q.layout.Fits n b.qubits)
    (E : Execution (2^b.qubits) (Fintype.card (Option (Bits n))))
    (A : ActualWord Q.layout (blockWord Q.mode b) E) : Q.execute n input = basisLabels E.actual := by
  rw [Q.execute_valid n input h fit, A.law]

end
end ActualCopy

section Taped

open Filter PublicHashKey InverterValidExecution InverterGateError InverterBornCode
open NativeSenderOpening NativeCHVCompiler
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

def castWord {p q : ℕ} (h : p = q) (l : List (PhysicalStep p)) : List (PhysicalStep q) := h ▸ l

theorem QuantumCode.actualCopy_of_castWord {w : ℕ → ℕ} (Q : QuantumCode w) (n : ℕ) (input : Bits (w n))
    {b : GateStream.Block} (parsed : Q.parsed n input = some b) (fit : Q.layout.Fits n b.qubits)
    {q : ℕ} (size : b.qubits = q) (E : Execution (2^q) (Fintype.card (Option (Bits n))))
    (A : ActualWord Q.layout (castWord size (blockWord Q.mode b)) E) :
    Q.execute n input = basisLabels E.actual := by
  subst q
  exact Q.actualCopy_of_word n input parsed fit E A

/-- The fixed bytecode at each requested precision comes with a raw emitted
word comparison on genuine selectors. It supplies no Born-law premise. -/
structure CopyPrograms where
  quantum : ℕ → QuantumCode (fun n => d n + width I f n)
  qubits : ℕ → ℕ → ℕ
  copy : (precision n : ℕ) → Bits (d n) → Copy I f n →
    Execution (2^qubits precision n) (Fintype.card (Option (Bits n)))
  emitted : ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
    ∃ (b : GateStream.Block) (size : b.qubits = qubits precision n),
      (quantum precision).parsed n (tapeInput n (f n x) (encode I f n p)) = some b ∧
      (quantum precision).layout.Fits n b.qubits ∧
      ActualWord (n := n) (quantum precision).layout (castWord size (blockWord (quantum precision).mode b))
        (copy precision n (f n x) p)

namespace CopyPrograms

variable {I f} (S : CopyPrograms I f)

def raw (precision : ℕ) : FairTapeMachine.Code backend (fun n => d n + width I f n) :=
  .call (S.quantum precision)

def taped (widthCode : FairTapeMachine.WidthCode (width I f)) (precision : ℕ) :
    FairTapeMachine.Taped backend d (width I f) := ⟨widthCode, S.raw precision⟩

theorem actualCopy (precision : ℕ) : ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
    (FairTapeMachine.original backend (fun n => d n + width I f n)).run (S.raw precision) n
        (tapeInput n (f n x) (encode I f n p)) = basisLabels (S.copy precision n (f n x) p).actual := by
  filter_upwards [S.emitted precision] with n emits
  intro x p
  obtain ⟨b,size,parsed,fit,acts⟩ := emits x p
  change (S.quantum precision).execute n (tapeInput n (f n x) (encode I f n p)) = _
  exact (S.quantum precision).actualCopy_of_castWord _ _ parsed fit size _ acts

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ) (u : J.Program) (sign : Bool) (k a : ℕ)

def IdealCopy : Prop := ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
  (S.copy precision n (f n x) p).ideal = register
    ((PooledInverterInstrument.native (InverterTapeTheorem.family J reflectionFor ideal u sign k a)).readAt
      n p.1 p.2 (f n x))

def LocalBudget : Prop := ∀ precision, ∃ degree : ℕ, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
  let E := S.copy precision n (f n x) p
  E.word.length+1 ≤ (n+1)^degree ∧
  (∀ g ∈ E.word, g.error ≤ inversePower n (precision+degree)) ∧
  E.readout.error ≤ inversePower n (precision+degree)

/-- Register the fixed word transducer in the raw model. A caller can later
install the fair-selector width controller with `SelectorWidthCode.attach`. -/
def rawLocalCompilation (idealCopy : S.IdealCopy J reflectionFor ideal u sign k a) (localBudget : S.LocalBudget) :
    LocalCompilation I f J reflectionFor ideal
      (fun w => FairTapeMachine.original backend (fun n => d n+w n)) u sign k a where
  code := S.raw
  workspace precision n := 2^(S.qubits precision n)
  copy := S.copy
  idealCopy := idealCopy
  actualCopy := S.actualCopy
  localBudget := localBudget

def localCompilation (widthCode : FairTapeMachine.WidthCode (width I f))
    (idealCopy : S.IdealCopy J reflectionFor ideal u sign k a) (localBudget : S.LocalBudget) :
    LocalCompilation I f J reflectionFor ideal (FairTapeMachine.augmented backend d) u sign k a where
  code := S.taped widthCode
  workspace precision n := 2^(S.qubits precision n)
  copy := S.copy
  idealCopy := idealCopy
  actualCopy := S.actualCopy
  localBudget := localBudget

end CopyPrograms

variable (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ) (u : J.Program) (sign : Bool) (k a : ℕ)

/-- For each generated copy, identify the ideal experiment and bound the local
implementation error. The emitted circuit determines the measured output law. -/
structure Certificate where
  programs : CopyPrograms I f
  idealCopy : programs.IdealCopy J reflectionFor ideal u sign k a
  localBudget : programs.LocalBudget

variable {I f J reflectionFor ideal u sign k a} in
def Certificate.toRaw (C : Certificate I f J reflectionFor ideal u sign k a) :
    LocalCompilation I f J reflectionFor ideal
      (fun w => FairTapeMachine.original backend (fun n => d n+w n)) u sign k a :=
  C.programs.rawLocalCompilation J reflectionFor ideal u sign k a C.idealCopy C.localBudget

end
end Taped

end OwfCommit.UniformInverter
