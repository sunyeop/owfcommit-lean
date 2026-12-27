import OwfCommit.Circuits.GateLists.BooleanClock
import OwfCommit.Circuits.GateLists.Controller

/-!
# Uniform classical circuits in place of online tape control

A pair of NAND arrays is generated from the unary size before the
transcript or measurement outcome is known. The fixed prefix ports also
handle arbitrarily long off-path queries. Both descriptions use the
same parser, the same fixed quantum wiring, and exactly the same measured
branches.
-/
namespace OwfCommit.CircuitModel

open CircuitBoolean (Clock)
open SharedOpeningProgram (Hardware guarded)
open UniformWordMachine (Result)
open WordAlgorithmGrowth

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

structure Network where
  gates : Clock
  reader : Clock

namespace Network
variable (B : Network)

def output (n : ℕ) (w : Message) := (B.gates.run n w).map Result.output

def denote : Interface where
  cap := B.reader.limit
  source n := boot (B.gates.limit n) (B.output n (SharedOpeningProgram.Query.source n).encode)
  load n d w := call (B.gates.limit n) d (B.output n w)
  read n w := (B.reader.value n (true :: w)).take (B.reader.limit n)
  bound _ _ := List.length_take_le _ _

def ofHardware (M : Hardware) : Network := ⟨Clock.compile M.gates,Clock.compile (guarded M.observer)⟩

private theorem emitted_bound (M : Hardware) (n : ℕ) (w v : Message)
    (h : emitted M n w = some v) : v.length ≤ M.gates.fuel n := by
  obtain ⟨a,run,rfl⟩ := Option.map_eq_some_iff.mp h
  have k := M.gates.run_bounds run
  exact k.1.trans k.2

theorem hardware_eq (M : Hardware) : (ofHardware M).denote = machine M := by
  refine interface_ext (Clock.compile_limit _) ?_ ?_ ?_
  · funext n
    simp only [denote,output,ofHardware,Clock.compile_limit,Clock.compile_run]
    exact boot_machine M n _ (emitted_bound M n _)
  · funext n d w
    simp only [denote,output,ofHardware,Clock.compile_limit,Clock.compile_run]
    exact call_machine M n d w _ (emitted_bound M n w)
  · funext n w
    simp only [denote,ofHardware,Clock.compile_limit,Clock.compile_value]
    exact List.take_of_length_le (SharedOpening.observe (guarded M.observer) n (true::w)).property

def ofController (A : Controller) : Network := ofHardware A.compile

theorem controller_eq (A : Controller) : (ofController A).denote = A.denote :=
  (hardware_eq A.compile).trans A.exact_interface.symm

def sites (n : ℕ) := B.gates.limit n * (10 * (B.gates.limit n + 1)^3)

theorem site_bound (n : ℕ) (b : GateStream.Block) (ok : b.qubits ≤ B.gates.limit n) :
    (array (B.gates.limit n) (B.gates.limit n) ok b.forward).size ≤ B.sites n :=
  CircuitGates.Circuit.size_le _

theorem limit_poly (C : Clock) : Poly id C.limit :=
  ((self id).fuel C.generator).mono fun n => (Nat.le_succ _).trans (C.dimensions n).1

/-- Count all NAND layers, all quantum locations, and the metered gate
parser on the entire response. This budget is independent of the query. -/
def budget (n : ℕ) :=
  (B.gates.cost n + B.gates.layerWork n) + (B.reader.cost n + B.reader.layerWork n) +
  B.sites n + 20 * (B.gates.generator.fuel n + 1)^2

open private OwfCommit.SharedOpeningProgram.unary_tail from OwfCommit.Model.SharedOpeningProgram

theorem parser_bound (n : ℕ) (w v : Message) (h : B.output n w = some v) :
    (GateStream.decodeMetered v).2 ≤ 20 * (B.gates.generator.fuel n + 1)^2 := by
  obtain ⟨a,ran,rfl⟩ := Option.map_eq_some_iff.mp h
  have fit : a.output.length ≤ B.gates.generator.fuel n := by
    unfold Clock.run Clock.read at ran
    obtain ⟨⟨s,u⟩,parse,e⟩ := Option.map_eq_some_iff.mp ran
    cases e
    have short := OwfCommit.SharedOpeningProgram.unary_tail parse
    simp only at short ⊢
    exact short.trans (by
      have le : ∀ v : Message, (CircuitNP.decode v).length ≤ v.length := by
        intro v
        unfold CircuitNP.decode
        rw [List.length_reverse,List.length_drop]
        have drop (u : Message) : (u.dropWhile (fun b => !b)).length ≤ u.length := by
          induction u with
          | nil => exact le_rfl
          | cons a u ih =>
            cases a
            · exact ih.trans (Nat.le_succ _)
            · exact le_rfl
        exact (Nat.sub_le ..).trans ((drop v.reverse).trans_eq List.length_reverse)
      apply (le _).trans
      rw [CircuitBoolean.Layout.run,List.length_ofFn]
      exact (B.gates.dimensions n).2.2)
  exact (GateStream.decodeMetered_bound _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ fit) 2))

theorem polynomial : Poly id B.budget := by
  have L := limit_poly B.gates
  have S : Poly id B.sites := L.mul ((const _ 10).mul ((L.add (const _ 1)).pow 3))
  exact ((B.gates.evaluation_polynomial.add B.reader.evaluation_polynomial).add S).add
    ((const _ 20).mul ((((self id).fuel B.gates.generator).add (const _ 1)).pow 2))

end Network
end
end OwfCommit.CircuitModel
