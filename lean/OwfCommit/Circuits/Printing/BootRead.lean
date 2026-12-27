import OwfCommit.Circuits.Printing.Boot

/-!
# The actual classical reader of the first measurement

The source query already contains its unary argument. Its boundary can
also be found after appending the measurement. Running the guarded
observer there yields the same word, including the timeout convention.
-/
namespace OwfCommit.PrintedCircuit.Static.Boot

open SharedOpeningProgram (Hardware guarded)
open CircuitModel (machine prepared Preparation physical)
open CircuitFreshSource (Source)
open FreshAncilla (generated_iff)
open CircuitDefer (Observer Queries)
open WordAlgorithmCalc (identity)
open WordAlgorithmRelease (literal)
open GateArithmeticPacket (cat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 3100

variable (M : Hardware)

def read (n : ℕ) (b : Bits (work M n)) :=
  (machine M).read n (CircuitAdaptiveSource.request n ++ List.ofFn b)

theorem observer : Observer id CircuitAdaptiveSource.request (read M) := by
  have p := WordAlgorithmJoin.size parsed_source.fits (work_size M)
  have F := appended_fit parsed_source.fits p
  let j (i : Queries (work M)) := i.1
  have n := (parsed_source.read (work M) p).seq (parsed_source.clock.restrict j)
  have e := (WordAlgorithmTotal.machine F (guarded M.observer)
    (cat F (literal F [true]) (identity _ _)) n).2.1
  apply e.output
  intro i
  exact (CircuitModel.observed (guarded M.observer) i.1
    (true :: (CircuitAdaptiveSource.request i.1 ++ List.ofFn i.2))).symm

def source : Source where
  data := data M
  data_width := width M
  work := work M
  records _ := 0
  operations n := (call M n).body
  valid n := (call M n).valid
  out := read M
  generated := (generated_iff parsed_source.fits).mpr ⟨uniform M,observer M⟩

def start (n : ℕ) : Preparation :=
  ⟨data M n,physical (call M n).rawWord⟩

theorem start_eq (n : ℕ) : start M n = (machine M).source n := by
  rw [start,raw]
  rfl

end
end OwfCommit.PrintedCircuit.Static.Boot
