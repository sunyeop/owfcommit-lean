import OwfCommit.Circuits.GateLists.Layer
import OwfCommit.Circuits.Turing.TM
import OwfCommit.Machines.WordAlgorithms.Growth

/-!
# Uniform adaptive circuit description

Each component is one clocked Turing machine for all sizes. The first
chooses the classically controlled gates in a fixed Q-by-Q array. The
second processes the measurement record. The qubit and sweep budget Q
is the first machine's clock, even on failed calls. The public message
alphabet reserves space for the interpreter's guard. It gives no extra
input to either machine.
-/
namespace OwfCommit.CircuitModel

open CircuitTM (Generator)
open SharedOpeningProgram (Hardware guarded)
open WordAlgorithmGrowth
open UniformWordMachine (Machine)

theorem interface_ext {A B : Interface} (cap : A.cap = B.cap)
    (src : A.source = B.source) (load : A.load = B.load) (read : A.read = B.read) : A = B := by
  cases A; cases B
  cases cap; cases src; cases load; cases read
  rfl

structure Controller where
  choose : Generator
  observe : Generator

namespace Controller
variable (A : Controller)

def capacity (n : ℕ) := max 1 (9 * A.observe.fuel n)

def result (n : ℕ) (w : Message) := (A.observe.run n w).getD []

theorem result_length (n : ℕ) (w : Message) : (A.result n w).length ≤ A.observe.fuel n := by
  unfold result
  cases h : A.observe.run n w with
  | none => exact Nat.zero_le _
  | some v => exact A.observe.length n w h

noncomputable def denote : Interface where
  cap := A.capacity
  source n := boot (A.choose.fuel n) (A.choose.run n (SharedOpeningProgram.Query.source n).encode)
  load s d w := call (A.choose.fuel s) d (A.choose.run s w)
  read := A.result
  bound n w := (A.result_length n w).trans (by unfold capacity; omega)

def compile : Hardware := ⟨A.choose.compile,A.observe.reader⟩

theorem capacity_eq (n : ℕ) : A.capacity n = (guarded A.compile.observer).fuel n := by
  change max 1 (9 * A.observe.fuel n) = (guarded A.observe.reader).fuel n
  have fuel : (guarded A.observe.reader).fuel n - 1 = 9 * A.observe.fuel n - 1 :=
    A.observe.reader_fuel n
  have pos : 0 < (guarded A.observe.reader).fuel n := by
    simp only [guarded,Machine.fuel]; positivity
  by_cases h : A.observe.coefficient = 0
  · simp [guarded,Machine.fuel,CircuitTM.Generator.reader,CircuitTM.Generator.fuel,h]
  · have hp : 0 < A.observe.fuel n := by
      unfold CircuitTM.Generator.fuel
      positivity
    omega

theorem chosen (n : ℕ) (w : Message) :
    emitted A.compile n w = A.choose.run n w := A.choose.correct n w

theorem emitted_le (n : ℕ) (w v : Message) (h : emitted A.compile n w = some v) :
    v.length ≤ A.choose.fuel n := A.choose.length n w ((A.chosen n w).symm.trans h)

theorem result_eq (n : ℕ) (w : Message) :
    A.result n w = (machine A.compile).read n w := by
  rw [machine_read,result,← A.observe.reader_correct]
  rfl

/-- Equality is for arbitrary input strings, including noncanonical
messages, malformed packets, insufficient widths and timeouts. -/
theorem exact_interface : A.denote = machine A.compile := by
  refine interface_ext (funext A.capacity_eq) ?_ ?_ (funext fun n => funext (A.result_eq n))
  · funext n
    change boot _ (A.choose.run n _) = _
    rw [← A.chosen,boot_machine _ _ _ (A.emitted_le _ _)]
  · funext s d w
    change call _ _ (A.choose.run s w) = _
    rw [← A.chosen,call_machine _ _ _ _ _ (A.emitted_le _ _)]

def sites (s : ℕ) := A.choose.fuel s * (10 * (A.choose.fuel s + 1)^3)

theorem array_cost (s : ℕ) (b : GateStream.Block) (h : b.qubits ≤ A.choose.fuel s) :
    (array (A.choose.fuel s) (A.choose.fuel s) h b.forward).size ≤ A.sites s :=
  CircuitGates.Circuit.size_le _

theorem sites_poly : Poly id A.sites := by
  have Q : Poly id A.choose.fuel := ⟨A.choose.coefficient,A.choose.degree,fun _ => le_rfl⟩
  exact Q.mul ((const _ 10).mul ((Q.add (const _ 1)).pow 3))

theorem read_poly : Poly id A.capacity :=
  ⟨(guarded A.compile.observer).coefficient,(guarded A.compile.observer).degree,
    fun n => (A.capacity_eq n).le⟩

end Controller
end OwfCommit.CircuitModel
