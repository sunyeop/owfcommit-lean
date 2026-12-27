import OwfCommit.Circuits.Adaptive.SourceLawNative
import OwfCommit.Circuits.Adaptive.VerifierCost

/-!
# Worst-case cost of the original adaptive source

The two fixed TM0 machines write the source circuit and read its actual
history. A transition count is taken from a halting run and is unique.
Each instruction has a dispatch cost, including a disabled block. The
branch charge counts the enabled gates and each measurement or NAND.
The data and record banks, both input tapes and both output words are
charged by length. There is no enumeration of histories.
-/
namespace OwfCommit.CircuitAdaptiveSource

open ArgumentReduction RelationExecution
open AdaptiveVerifier (Control branch branch_le)
open CircuitDefer (Queries)
open CircuitFeedforward (encode generated_iff)
open UniformTuringMachine (advance stuck)
open CircuitTMReverse (Symbol)
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmJoin (size)
open FiniteGateSet (basis)
open Turing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600

section Timing

variable {X : Type} {r : X → ℕ} {u v : X → Message} (T : Control r u v) (x : X)

/-- Exact transition count, without a clock condition in the definition. -/
def Elapsed (t : ℕ) : Prop :=
  letI : Inhabited T.State := T.start
  ∃ z : TM0.Cfg Symbol T.State,
    (advance T.table)^[t] (some (TM0.init ((u x).map some))) = some z ∧
    TM0.step T.table z = none ∧ z.Tape.right₀ = ListBlank.mk ((v x).map some)

theorem elapsed_exists : ∃ t ≤ T.clock (r x), Elapsed T x t := by
  obtain ⟨z,⟨e⟩,stop,out⟩ := T.runs x
  exact ⟨e.steps,e.steps_le_m,z,e.evals_in_steps,stop,out⟩

def ticks : ℕ := (elapsed_exists T x).choose

theorem ticks_le : ticks T x ≤ T.clock (r x) :=
  (elapsed_exists T x).choose_spec.1

theorem ticks_elapsed : Elapsed T x (ticks T x) :=
  (elapsed_exists T x).choose_spec.2

variable {T x} {i j : ℕ}

private theorem Elapsed.le (p : Elapsed T x i) (q : Elapsed T x j) : i ≤ j := by
  let _ : Inhabited T.State := T.start
  obtain ⟨_,e,_,_⟩ := p
  obtain ⟨z,f,stop,_⟩ := q
  by_contra! lt
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le lt
  have done : advance T.table (some z) = none := stop
  rw [show i = k + 1 + j by omega,Function.iterate_add_apply,f,
    Function.iterate_succ_apply,done,stuck] at e
  contradiction

theorem Elapsed.eq_ticks (p : Elapsed T x i) : i = ticks T x :=
  le_antisymm (p.le (ticks_elapsed T x)) ((ticks_elapsed T x).le p)

end Timing

namespace Source

variable (A : Source)

def writer : Control id request (fun n => encode (A.operations n)) :=
  Classical.choice (Control.exists_of A.generated.1)

def reader : Control (fun i : Queries A.records => i.1)
    (fun i => request i.1 ++ List.ofFn i.2) (fun i => A.out i.1 i.2) :=
  Classical.choice (Control.exists_of A.generated.2)

/-- The writer sees the request. The reader sees a second copy and the
record bank. Two final halt checks are charged as well as transitions. -/
def setup (n : ℕ) :=
  (request n).length + (encode (A.operations n)).length +
    A.data n + A.records n + (A.operations n).length +
    ((request n).length + A.records n) + 2

theorem setup_poly : Poly id A.setup := by
  have U := ((generated_iff fits).mp A.generated).1
  have Q := size fits U.data
  have R := size fits U.records
  have D := size fits U.count
  have L := A.generated.1.length fits
  have W : Poly id (fun n => (request n).length) := fits
  exact (((((W.add L).add Q).add R).add D).add (W.add R)).add (const id 2)

def charge (n : ℕ) (h : Bits (A.records n)) (i j : ℕ) :=
  i + j + A.setup n + branch (A.operations n) h + (A.out n h).length

def actual (n : ℕ) (h : Bits (A.records n)) :=
  A.charge n h (ticks A.writer n) (ticks A.reader ⟨n,h⟩)

def path (n : ℕ) (h : Bits (A.records n)) :=
  A.charge n h (A.writer.clock n) (A.reader.clock n)

def time (n : ℕ) :=
  A.writer.clock n + A.reader.clock n + A.setup n +
    CircuitDefer.cost (A.operations n) + A.width n

theorem time_poly : Poly id A.time := by
  have U := ((generated_iff fits).mp A.generated).1
  exact (((A.writer.poly.add A.reader.poly).add A.setup_poly).add
    (size fits (U.src_cost fits))).add A.width_poly

theorem actual_le (n : ℕ) (h : Bits (A.records n)) : A.actual n h ≤ A.path n h :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (ticks_le A.writer n) (ticks_le A.reader ⟨n,h⟩)) _) _) _

theorem path_le (n : ℕ) (h : Bits (A.records n)) : A.path n h ≤ A.time n :=
  Nat.add_le_add (Nat.add_le_add_left (branch_le _ _) _) (A.out_le n h)

theorem path_poly :
    Poly (fun x : Queries A.records => x.1) (fun x => A.path x.1 x.2) :=
  (A.time_poly.restrict (fun x : Queries A.records => x.1)).mono
    fun x => A.path_le x.1 x.2

theorem actual_poly :
    Poly (fun x : Queries A.records => x.1) (fun x => A.actual x.1 x.2) :=
  A.path_poly.mono fun x => A.actual_le x.1 x.2

theorem polynomial : ∃ c k : ℕ, ∀ n (h : Bits (A.records n)) i j,
    Elapsed A.writer n i → Elapsed A.reader ⟨n,h⟩ j →
      A.charge n h i j ≤ c*(n+1)^k := by
  obtain ⟨c,k,bound⟩ := A.actual_poly
  refine ⟨c,k,fun n h i j p q => ?_⟩
  rw [p.eq_ticks,q.eq_ticks]
  exact bound ⟨n,h⟩

/-- The same polynomial applies to all histories, including those of
zero Born weight. Every pair of halting runs has the indicated cost. -/
def Cost : Prop :=
  Poly id A.time ∧ ∀ n (h : Bits (A.records n)),
    Elapsed A.writer n (ticks A.writer n) ∧
    Elapsed A.reader ⟨n,h⟩ (ticks A.reader ⟨n,h⟩) ∧
    (∀ i j, Elapsed A.writer n i → Elapsed A.reader ⟨n,h⟩ j →
      A.charge n h i j = A.actual n h) ∧
    A.actual n h ≤ A.path n h ∧ A.path n h ≤ A.time n

theorem cost : A.Cost := by
  refine ⟨A.time_poly,fun n h => ⟨ticks_elapsed _ _,ticks_elapsed _ _,?_,
    A.actual_le n h,A.path_le n h⟩⟩
  intro i j p q
  rw [p.eq_ticks,q.eq_ticks]
  rfl

/-- A sample carries the conditional state of one positive branch
whose execution cost is covered by the common bound. -/
theorem sample_cost {R : Relation} (f : A.FalseOnly R) (n : ℕ)
    (z : FalseSample R) (hz : z ∈ (A.generate f n).law.support) :
    ∃ i ∈ (A.law n).support, A.statement n i = z.statement ∧
      workspace (A.posterior n i) = z.prover ∧
      A.actual n ((basis _).symm i) ≤ A.time n := by
  have seen : (z.statement,z.prover) ∈ (A.joint n).support := by
    rw [← A.generate_joint f n,PMF.mem_support_map_iff]
    exact ⟨z,hz,rfl⟩
  obtain ⟨i,hi,eq,mem⟩ := (A.joint_support n _ _).mp seen
  exact ⟨i,hi,eq,mem,(A.actual_le n _).trans (A.path_le n _)⟩

end Source
end
end OwfCommit.CircuitAdaptiveSource
