import OwfCommit.Circuits.Ancillas.SourceInstall
import OwfCommit.Circuits.Ancillas.SourceNative
import OwfCommit.Circuits.Adaptive.SourceCost

/-!
# Worst-case cost of preparing a statement with temporary qubits

The retained-width transducer, program writer and observer are timed
separately. Each work qubit is measured after the adaptive instructions.
Earlier guards cannot see terminal results. The polynomial covers all
outcomes including those of zero Born weight.
-/
namespace OwfCommit.CircuitFreshSource.Source

open ArgumentReduction RelationExecution
open CircuitAdaptiveSource (request fits Elapsed ticks ticks_le ticks_elapsed)
open CircuitAdaptiveSource.Source (workspace)
open AdaptiveVerifier (Control branch branch_le)
open CircuitDefer (Queries)
open CircuitFeedforward (encode poly_iff)
open FreshAncilla (bits generated_iff results)
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmJoin (size digits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable (A : Source)

abbrev History (n : ℕ) := Bits (A.work n + A.records n)
abbrev Inputs := Queries (fun n => A.work n + A.records n)

def sizer : Control id request (digits A.data) :=
  Classical.choice (Control.exists_of ((poly_iff fits).mpr A.retained))

def writer : Control id request (fun n => encode (A.operations n)) :=
  Classical.choice (Control.exists_of A.generated.1)

def reader : Control (fun i : A.Inputs => i.1)
    (fun i => request i.1 ++ List.ofFn i.2) (fun i => A.out i.1 i.2) :=
  Classical.choice (Control.exists_of A.generated.2)

theorem data_poly : Poly id A.data := size fits A.retained

theorem work_poly : Poly id A.work := by
  have D := size fits ((generated_iff fits).mp A.generated).1.data
  exact D.mono fun n => Nat.le_add_left _ _

theorem records_poly : Poly id A.records :=
  size fits ((generated_iff fits).mp A.generated).1.records

/-- Charge three input words, two printer outputs, allocation of
the banks, a dispatch per instruction and the halt checks. -/
def setup (n : ℕ) :=
  (request n).length + A.data n +
    ((request n).length + (encode (A.operations n)).length) +
    ((request n).length + (A.work n + A.records n)) +
    (A.data n + A.work n) + A.records n + (A.operations n).length + 3

theorem setup_poly : Poly id A.setup := by
  have U := ((generated_iff fits).mp A.generated).1
  have Q := size fits U.data
  have R := A.records_poly
  have D := size fits U.count
  have L := A.generated.1.length fits
  have W : Poly id (fun n => (request n).length) := fits
  have T := ((W.add A.data_poly).add (W.add L)).add (W.add (A.work_poly.add R))
  exact (((T.add Q).add R).add D).add (const id 3)

def recordBits (n : ℕ) (h : A.History n) : Bits (A.records n) :=
  fun i => h (Fin.natAdd (A.work n) i)

theorem recordBits_bits (n : ℕ) (u : Fin (2^A.work n)) (h : Bits (A.records n)) :
    A.recordBits n (bits u h) = h := by
  funext i
  rw [recordBits,bits,Fin.append_right]

theorem recordBits_readout (n : ℕ) (i : A.Outcome n) :
    A.recordBits n (A.readout n i) = (results (A.work n) (A.records n) i).2 :=
  A.recordBits_bits n _ _

def charge (n : ℕ) (h : A.History n) (a i j : ℕ) :=
  a + i + j + A.setup n + branch (A.operations n) (A.recordBits n h) +
    A.work n + (A.out n h).length

def actual (n : ℕ) (h : A.History n) :=
  A.charge n h (ticks A.sizer n) (ticks A.writer n) (ticks A.reader ⟨n,h⟩)

def path (n : ℕ) (h : A.History n) :=
  A.charge n h (A.sizer.clock n) (A.writer.clock n) (A.reader.clock n)

def time (n : ℕ) :=
  A.sizer.clock n + A.writer.clock n + A.reader.clock n + A.setup n +
    CircuitDefer.cost (A.operations n) + A.work n + A.width n

theorem time_poly : Poly id A.time := by
  have U := ((generated_iff fits).mp A.generated).1
  have T := (A.sizer.poly.add A.writer.poly).add A.reader.poly
  exact (((T.add A.setup_poly).add (size fits (U.src_cost fits))).add A.work_poly).add A.width_poly

theorem actual_le (n : ℕ) (h : A.History n) : A.actual n h ≤ A.path n h := by
  have T := Nat.add_le_add (Nat.add_le_add (ticks_le A.sizer n) (ticks_le A.writer n))
    (ticks_le A.reader ⟨n,h⟩)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right T _) _) _) _

theorem path_le (n : ℕ) (h : A.History n) : A.path n h ≤ A.time n :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (branch_le _ _) _) _) (A.out_le n h)

theorem path_poly :
    Poly (fun x : A.Inputs => x.1) (fun x => A.path x.1 x.2) :=
  (A.time_poly.restrict (fun x : A.Inputs => x.1)).mono
    fun x => A.path_le x.1 x.2

theorem actual_poly :
    Poly (fun x : A.Inputs => x.1) (fun x => A.actual x.1 x.2) :=
  A.path_poly.mono fun x => A.actual_le x.1 x.2

theorem polynomial : ∃ c k : ℕ, ∀ n (h : A.History n) a i j,
    Elapsed A.sizer n a → Elapsed A.writer n i → Elapsed A.reader ⟨n,h⟩ j →
      A.charge n h a i j ≤ c*(n+1)^k := by
  obtain ⟨c,k,bound⟩ := A.actual_poly
  refine ⟨c,k,fun n h a i j d p q => ?_⟩
  rw [d.eq_ticks,p.eq_ticks,q.eq_ticks]
  exact bound ⟨n,h⟩

/-- The same polynomial applies to all histories, including those of
zero Born weight. Every triple of halting runs has the indicated cost. -/
def Cost : Prop :=
  Poly id A.time ∧ ∀ n (h : A.History n),
    Elapsed A.sizer n (ticks A.sizer n) ∧
    Elapsed A.writer n (ticks A.writer n) ∧
    Elapsed A.reader ⟨n,h⟩ (ticks A.reader ⟨n,h⟩) ∧
    (∀ a i j, Elapsed A.sizer n a → Elapsed A.writer n i → Elapsed A.reader ⟨n,h⟩ j →
      A.charge n h a i j = A.actual n h) ∧
    A.actual n h ≤ A.path n h ∧ A.path n h ≤ A.time n

theorem cost : A.Cost := by
  refine ⟨A.time_poly,fun n h => ⟨ticks_elapsed _ _,ticks_elapsed _ _,ticks_elapsed _ _,?_,
    A.actual_le n h,A.path_le n h⟩⟩
  intro a i j d p q
  rw [d.eq_ticks,p.eq_ticks,q.eq_ticks]
  rfl

/-- A sample carries the conditional state of one positive branch
whose execution cost is covered by the common bound. -/
theorem sample_cost {R : Relation} (f : A.FalseOnly R) (n : ℕ)
    (z : FalseSample R) (hz : z ∈ (A.generate f n).law.support) :
    ∃ i ∈ (A.law n).support, A.statement n i = z.statement ∧
      workspace (A.posterior n i) = z.prover ∧
      A.actual n (A.readout n i) ≤ A.time n := by
  have seen : (z.statement,z.prover) ∈ (A.joint n).support := by
    rw [← A.generate_joint f n,PMF.mem_support_map_iff]
    exact ⟨z,hz,rfl⟩
  obtain ⟨i,hi,eq,mem⟩ := (A.joint_support n _ _).mp seen
  exact ⟨i,hi,eq,mem,(A.actual_le n _).trans (A.path_le n _)⟩

end
end OwfCommit.CircuitFreshSource.Source
