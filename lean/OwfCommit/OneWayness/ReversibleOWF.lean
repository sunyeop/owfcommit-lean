import OwfCommit.OneWayness.ReversibleOWFInput
import OwfCommit.OneWayness.ReversibleOWFReadout
import OwfCommit.OneWayness.ReversibleOWFCost
import OwfCommit.Extraction.CHV.StartupWirePadding

/-! The native classical OWF evaluator becomes a clean reversible XOR oracle. -/
namespace OwfCommit.ReversibleOWF

open SimulatorCost FiniteGateSet UniformWordMachine UniformInverter
open OpeningControlledGate (Word)
open ReversibleTransducerLogic (Test eval)
open ReversibleTransducerSchedule (Network initialBits)
open ReversibleTransducerSemantics (Snapshot)
open ReversibleTransducerStep (width encode Fits)
open PooledInverterSynthesis (Polynomial)
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.HonestTapeCost.Poly.mono OwfCommit.HonestTapeCost.Poly.add
  OwfCommit.HonestTapeCost.Poly.mul OwfCommit.HonestTapeCost.Poly.constant from OwfCommit.Trees.HonestTapeCost

local notation "polyMono" => OwfCommit.HonestTapeCost.Poly.mono
local notation "polyAdd" => OwfCommit.HonestTapeCost.Poly.add
local notation "polyMul" => OwfCommit.HonestTapeCost.Poly.mul
local notation "polyConst" => OwfCommit.HonestTapeCost.Poly.constant

/-- The machine receives the public unary prefix and `n` data bits. -/
def capacity (M : Machine) (n : ℕ) : ℕ := 2*n+1+M.fuel n

def network (M : Machine) (n k : ℕ) : Network n (width M.program (capacity M n)) k :=
  ⟨ReversibleOWFInput.init M.program n (capacity M n),
    ReversibleTransducerStep.clauses M.program (capacity M n),
    ReversibleOWFReadout.readout M.program (capacity M n) k⟩

abbrev qubits (M : Machine) (n k : ℕ) : ℕ :=
  ReversibleTransducerSchedule.size n (width M.program (capacity M n)) k (M.fuel n)

def compileAtWidth (M : Machine) (n k : ℕ) : Word (qubits M n k) :=
  ReversibleTransducerSchedule.compile (network M n k) (M.fuel n)

def compile {d : ℕ → ℕ} (C : ClassicalCode d) (n : ℕ) : Word (qubits C.machine n (d n)) :=
  compileAtWidth C.machine n (d n)

/-- Literal input and output registers, with all intervening work registers blank. -/
def registers (M : Machine) (n k : ℕ) (x : Bits n) (z : Bits k) : Bits (qubits M n k) :=
  initialBits x z

private theorem encoded_trace (M : Machine) (n k : ℕ) (x : Bits n) (t : ℕ) (clock : t ≤ M.fuel n) :
    let N := network M n k
    (ReversibleTransducerSchedule.advanceBits N)^[t] (ReversibleTransducerSchedule.computed N x) =
      encode M.program (capacity M n) ((Snapshot.tick M.program)^[t]
        (Snapshot.start M.program (inputWord n x))) := by
  dsimp only
  induction t with
  | zero => exact ReversibleOWFInput.init_exact M.program n (capacity M n) x
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    have bounded := (Snapshot.iterate_bounds M.program t (inputWord n x)).1
    have fits : Fits M.program (capacity M n)
        ((Snapshot.tick M.program)^[t] (Snapshot.start M.program (inputWord n x))) := by
      intro j
      have hj := bounded j
      change (((Snapshot.tick M.program)^[t] (Snapshot.start M.program (inputWord n x))).cells[j.val]'j.isLt).length ≤
        2*n+1+M.fuel n+1
      rw [inputWord_length] at hj
      omega
    exact ReversibleTransducerStep.stepBits_encode M.program _ _ fits

theorem decodedBits_eval {d : ℕ → ℕ} (C : ClassicalCode d) (n : ℕ) (x : Bits n) :
    ReversibleTransducerSchedule.decodedBits (network C.machine n (d n)) (C.machine.fuel n) x =
      C.eval n x := by
  let M := C.machine
  let t := M.fuel n
  let s := (Snapshot.tick M.program)^[t] (Snapshot.start M.program (inputWord n x))
  have fits : s.revOutput.length ≤ capacity M n := by
    have bounds := (Snapshot.iterate_bounds M.program t (inputWord n x)).2
    exact (bounds.1.trans bounds.2).trans (by unfold capacity t; omega)
  unfold ReversibleTransducerSchedule.decodedBits
  rw [encoded_trace M n (d n) x t le_rfl]
  calc
    _ = ReversibleOWFReadout.evalResult (d n) s.result :=
      ReversibleOWFReadout.readout_exact M.program (capacity M n) (d n) s fits
    _ = C.eval n x := by
      change ReversibleOWFReadout.evalResult (d n)
        ((Snapshot.tick M.program)^[t] (Snapshot.start M.program (inputWord n x))).result = _
      rw [Snapshot.result_run]
      rfl

/-- Exact `|x,z⟩ → |x,z XOR C.eval n x⟩` in the physical wire order. -/
theorem run_entry {d : ℕ → ℕ} (C : ClassicalCode d) (n : ℕ) (x : Bits n) (z : Bits (d n))
    (a : Bits (qubits C.machine n (d n))) :
    run (compile C n) (basis _ a) (basis _ (registers C.machine n (d n) x z)) =
      if a = registers C.machine n (d n) x (fun j => xor (z j) (C.eval n x j)) then 1 else 0 := by
  unfold compile compileAtWidth registers
  rw [ReversibleTransducerSchedule.compile_entry,decodedBits_eval C n x]

/-- Spectator qubits are acted on by the identity, also for entangled inputs. -/
theorem run_reference_entry {d : ℕ → ℕ} (C : ClassicalCode d) (n ref : ℕ) (x : Bits n) (z : Bits (d n))
    (a : Bits (qubits C.machine n (d n))) (u v : Fin (2^ref)) :
    let q := qubits C.machine n (d n)
    run (CHVStartupWirePadding.padWord ref (compile C n))
        (CHVStartupWirePadding.pairBasis q ref (basis q a,u))
        (CHVStartupWirePadding.pairBasis q ref (basis q (registers C.machine n (d n) x z),v)) =
      if u = v then if a = registers C.machine n (d n) x (fun j => xor (z j) (C.eval n x j))
        then 1 else 0 else 0 := by
  dsimp only
  rw [CHVStartupWirePadding.run_pad_entry,run_entry]

/-- Number of individual native gates in the computation, output tests and reverse computation. -/
theorem compileAtWidth_length (M : Machine) (n k : ℕ) :
    let s := width M.program (capacity M n)
    (compileAtWidth M n k).length ≤
      2*(70*s+M.fuel n*(70*(s*(3*(M.program.extraLabels+2)))))+133*k := by
  let p := M.program
  let cap := capacity M n
  let s := width p cap
  apply ReversibleOWFCost.compile_length
    (network M n k) (M.fuel n) s (s*(3*(p.extraLabels+2))) k
  · calc
      _ ≤ ∑ _ : Fin s, (1 : ℕ) := Finset.sum_le_sum (fun i _ => ReversibleOWFInput.init_count p n cap i)
      _ = s := by simp
  · calc
      _ ≤ ∑ _ : Fin s, (3*(p.extraLabels+2)) := Finset.sum_le_sum
        (fun i _ => ReversibleTransducerStep.clauses_count p cap i)
      _ = s*(3*(p.extraLabels+2)) := by simp
  · calc
      _ ≤ ∑ _ : Fin k, (1 : ℕ) := Finset.sum_le_sum (fun i _ => ReversibleOWFReadout.readout_count p cap k i)
      _ = k := by simp
  · intro i t ht
    exact (ReversibleOWFInput.init_arity p n cap i t ht).trans (by decide)
  · exact ReversibleTransducerStep.clause_width p cap
  · exact ReversibleOWFReadout.readout_arity p cap k

private theorem polynomial_fuel (M : Machine) : Polynomial M.fuel :=
  ⟨M.coefficient,M.degree,fun _ => le_rfl⟩

private theorem polynomial_n : Polynomial (fun n => n) := ⟨1,1,by simp⟩

private theorem polynomial_snapshot (M : Machine) : Polynomial (fun n => width M.program (capacity M n)) :=
  let cap := polyAdd (polyAdd (polyMul (polyConst 2) polynomial_n) (polyConst 1)) (polynomial_fuel M)
  polyAdd (polyConst (M.program.extraLabels+2))
    (polyMul (polyConst (M.program.extraStacks+3)) (polyMul (polyAdd cap (polyConst 1)) (polyConst 2)))

theorem polynomial_gates {d : ℕ → ℕ} (C : ClassicalCode d) : Polynomial (fun n => (compile C n).length) :=
  let M := C.machine
  let s := polynomial_snapshot M
  let step := polyMul (polyConst 70) (polyMul s (polyConst (3*(M.program.extraLabels+2))))
  polyMono (polyAdd (polyMul (polyConst 2) (polyAdd (polyMul (polyConst 70) s) (polyMul (polynomial_fuel M) step)))
    (polyMul (polyConst 133) C.inputPolynomial)) (fun n => compileAtWidth_length M n (d n))

theorem polynomial_qubits {d : ℕ → ℕ} (C : ClassicalCode d) :
    Polynomial (fun n => qubits C.machine n (d n)) :=
  polyAdd (polyAdd (polyAdd polynomial_n (polyMul (polyAdd (polynomial_fuel C.machine) (polyConst 1))
    (polynomial_snapshot C.machine))) C.inputPolynomial) (polyConst 1)

/-- Providing a separate executable width code makes circuit generation depend
only on its computed width and the finite OWF instruction table. -/
def blockWithWidth {d : ℕ → ℕ} (C : ClassicalCode d) (W : FairTapeMachine.WidthCode d) (n : ℕ) :
    GateStream.Block :=
  let k := (W.execute n).1
  ⟨qubits C.machine n k,compileAtWidth C.machine n k,[],[]⟩

theorem blockWithWidth_eq {d : ℕ → ℕ} (C : ClassicalCode d) (W : FairTapeMachine.WidthCode d) (n : ℕ) :
    blockWithWidth C W n = ⟨qubits C.machine n (d n),compile C n,[],[]⟩ := by
  unfold blockWithWidth compile
  rw [W.result]

def opcodeStreamWithWidth {d : ℕ → ℕ} (C : ClassicalCode d) (W : FairTapeMachine.WidthCode d)
    (n : ℕ) : List Bool := GateStream.encode (blockWithWidth C W n)

theorem opcodeStreamWithWidth_decodes {d : ℕ → ℕ} (C : ClassicalCode d) (W : FairTapeMachine.WidthCode d)
    (n : ℕ) :
    GateStream.decode (opcodeStreamWithWidth C W n) = some ⟨qubits C.machine n (d n),compile C n,[],[]⟩ := by
  rw [opcodeStreamWithWidth,GateStream.decode_encode,blockWithWidth_eq]

/-- Specialize directly to the evaluator furnished by the manuscript's native
one-way-function assumption. Width synthesis is a separate operation. -/
theorem of_owf {d : ℕ → ℕ} {f : FunctionFamily d}
    (h : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f) :
    ∃ C : ClassicalCode d, Polynomial (fun n => (compile C n).length) ∧
      (∀ n (x : Bits n) (z : Bits (d n)) (a : Bits (qubits C.machine n (d n))),
        run (compile C n) (basis _ a) (basis _ (registers C.machine n (d n) x z)) =
          if a = registers C.machine n (d n) x (fun j => xor (z j) (f n x j)) then 1 else 0) := by
  obtain ⟨C,agree⟩ := h.computable
  change ClassicalCode d at C
  change C.eval = f at agree
  exact ⟨C,polynomial_gates C,fun n x z a => by simpa only [agree] using run_entry C n x z a⟩

end OwfCommit.ReversibleOWF
