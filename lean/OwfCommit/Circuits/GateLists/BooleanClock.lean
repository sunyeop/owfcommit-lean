import OwfCommit.Circuits.GateLists.BooleanLayout
import OwfCommit.Circuits.AdaptiveControl.AdaptiveCompilerScopeInput
import OwfCommit.Machines.WordAlgorithms.Total

/-!
# A length-generated Boolean controller for every clocked query

The public clock parameter selects the circuit. The query, its length,
and all measurement outcomes are unknown at generation time. At most
one input cell can be inspected per step. A bounded prefix, terminated
and padded to a fixed input width, therefore suffices on all histories.
The result records a timeout separately from a successful empty output.
-/
namespace OwfCommit.CircuitBoolean

open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine Program Result)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack)
open WordAlgorithmTotal (report)
open SharedOpeningProgram (guarded guardProgram)

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

/-- One circuit description per public parameter. Its input limit is
written along with the gates, so a choice of limit cannot convey advice. -/
structure Clock where
  limit : ℕ → ℕ
  layout : ∀ n, Layout (limit n+1)
  generator : Machine
  emits : ∀ n, Outputs generator n (ones n) (pack (limit n) (layout n).encode)

namespace Clock

/-- Stop at the public limit even on an arbitrarily long input.
This code never computes the length of the entire message. -/
def pad : ℕ → Message → Message
  | 0, _ => [true]
  | t+1, [] => true :: List.replicate (t+1) false
  | t+1, b::w => b :: pad t w

theorem pad_eq (t : ℕ) (w : Message) :
    pad t w = w.take t ++ (true :: List.replicate (t - (w.take t).length) false) := by
  induction t generalizing w with
  | zero => simp [pad]
  | succ t ih =>
    cases w with
    | nil => simp [pad]
    | cons b w => simp [pad,ih]

@[simp] theorem pad_length (t : ℕ) (w : Message) : (pad t w).length = t+1 := by
  rw [pad_eq,List.length_append,List.length_cons,List.length_replicate]
  have h := List.length_take_le t w
  omega

@[simp] theorem decode_pad (t : ℕ) (w : Message) : CircuitNP.decode (pad t w) = w.take t := by
  rw [pad_eq]
  simp [CircuitNP.decode,List.append_assoc]

theorem pad_agree {t : ℕ} {w v : Message} (h : w.take t = v.take t) : pad t w = pad t v := by
  rw [pad_eq,pad_eq,h]

/-- A unary step count, then the exact output including trailing zeros.
The timeout word has no delimiter at all. -/
def read (w : Message) : Option Result :=
  (GraphWire.readUnary w).map fun (t,u) => ⟨u,t⟩

@[simp] theorem read_report (a : Option Result) : read (report a) = a := by
  cases a with
  | none => rfl
  | some a =>
    rw [read,report,show GraphWire.readUnary (pack a.steps a.output) =
      some (a.steps,a.output) from GraphWire.readUnary_prefix ..]
    rfl

variable (C : Clock)

def run (n : ℕ) (w : Message) : Option Result :=
  read (CircuitNP.decode ((C.layout n).run (pad (C.limit n) w)))

def value (n : ℕ) (w : Message) : Message :=
  ((C.run n w).map Result.output).getD []

theorem run_agree (n : ℕ) {w v : Message}
    (h : w.take (C.limit n) = v.take (C.limit n)) : C.run n w = C.run n v := by
  rw [run,run,pad_agree h]

/-- Charge for the generator, bounded tape reads and padding writes,
all NAND/input/constant wires, then two scans of the output. -/
def cost (n : ℕ) :=
  C.generator.fuel n + 2*(C.limit n+1) + (C.layout n).wireCount + 2*((C.layout n).capacity+1)

theorem dimensions (n : ℕ) :
    C.limit n+1 ≤ C.generator.fuel n ∧
    (C.layout n).wireCount ≤ C.generator.fuel n ∧
    (C.layout n).capacity+1 ≤ C.generator.fuel n := by
  obtain ⟨a,h,out⟩ := C.emits n
  obtain ⟨len,spent⟩ := C.generator.run_bounds h
  rw [out,WordAlgorithmPair.pack_len] at len
  have wires := (C.layout n).size_le
  have outputs : (C.layout n).capacity + 1 ≤ (C.layout n).encode.length := by
    rw [Layout.encode,WordAlgorithmPair.pack_len]
    omega
  omega

theorem polynomial : Poly id C.cost := by
  refine ⟨6*C.generator.coefficient,C.generator.degree,fun n => ?_⟩
  rw [Nat.mul_assoc]
  change C.cost n ≤ 6*C.generator.fuel n
  have bounds := C.dimensions n
  unfold cost
  omega

/-- The layer-by-layer interpreter in `CircuitNP.run` can also update every
wire at every layer. It uses as many layers as wires in each component. -/
def layerWork (n : ℕ) := ∑ i, (((C.layout n).net i).1 + 1)^2

theorem layerWork_le (n : ℕ) : C.layerWork n ≤ (C.layout n).wireCount^2 := by
  let wires := fun i => ((C.layout n).net i).1 + 1
  have component (i) : wires i ≤ (C.layout n).wireCount :=
    Finset.single_le_sum (f := wires) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  calc
    C.layerWork n ≤ ∑ i, wires i * (C.layout n).wireCount :=
      Finset.sum_le_sum fun i _ => by rw [pow_two]; exact Nat.mul_le_mul_left _ (component i)
    _ = _ := by rw [← Finset.sum_mul,pow_two]; rfl

theorem evaluation_polynomial : Poly id (fun n => C.cost n + C.layerWork n) := by
  have wires : Poly id (fun n => (C.layout n).wireCount) :=
    ((self id).fuel C.generator).mono fun n => (C.dimensions n).2.1
  exact C.polynomial.add ((wires.pow 2).mono C.layerWork_le)

private def emulate (P : Program) (w : Message) : Message :=
  report (P.run (w.length-1) (CircuitNP.decode w))

private theorem emulate_computes (P : Program) : Computes List.length id (emulate P) := by
  have F : Fits List.length (id : Message → Message) := self _
  have word := MachineNP.Prepare.decode F (identity _ _)
  have fuel := WordAlgorithmSub.minus F (WordAlgorithmLength.length F) (number F 1)
  exact (WordAlgorithmTotal.simulate F P word fuel).1

private theorem build (M : Machine) (B : Family) :
    ∃ G : Machine, ∀ n, Outputs G n (ones n)
      (pack (M.fuel n) (B.layout (M.fuel n+1)).encode) := by
  have input : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have time : Computes id (digits id) (digits M.fuel) :=
    WordAlgorithmMul.fuel input (identity _ _) M.coefficient M.degree
  have width := plus input time (number input 1)
  have desc := width.seq ((B.describe_all.restrict (fun n => M.fuel n+1)).raise
    (WordAlgorithmJoin.size input width))
  have packet := WordAlgorithmPair.mk input time desc
  exact WordAlgorithmRelease.machine packet (fits_of_computes packet input)

/-- One fixed collection of NAND wires at each public size simultaneously
implements all queries, including timeouts and invalid queries. -/
theorem exists_exact (M : Machine) : ∃ D : Clock, D.limit = M.fuel ∧ D.run = M.run := by
  obtain ⟨B,bound,correct⟩ := of_computes (emulate_computes M.program)
  obtain ⟨G,generates⟩ := build M B
  let D : Clock := ⟨M.fuel,fun n => B.layout (M.fuel n+1),G,generates⟩
  refine ⟨D,rfl,?_⟩
  funext n w
  let z := pad (M.fuel n) w
  have same : (B.layout (M.fuel n+1)).run z = B.run z := by
    rw [← pad_length (M.fuel n) w]
    exact B.layout_run z
  have decoded := CircuitNP.decode_seed (v := B.capacity z.length) (k := B.capacity z.length+1)
    (emulate M.program z) (Nat.lt_succ_of_le (bound z)) le_rfl
  rw [List.take_of_length_le (by rw [List.length_ofFn])] at decoded
  change read (CircuitNP.decode ((B.layout (M.fuel n+1)).run z)) = M.run n w
  rw [same,correct,decoded,emulate,read_report]
  unfold z
  rw [pad_length,decode_pad,Nat.add_sub_cancel]
  exact AdaptiveCompilerScope.Input.run_take M n _ _ (by simp)

noncomputable def compile (M : Machine) : Clock := (exists_exact M).choose

@[simp] theorem compile_limit (M : Machine) : (compile M).limit = M.fuel :=
  (exists_exact M).choose_spec.1

@[simp] theorem compile_run (M : Machine) (n : ℕ) (w : Message) :
    (compile M).run n w = M.run n w :=
  congrFun (congrFun (exists_exact M).choose_spec.2 n) w

theorem compile_value (M : Machine) (n : ℕ) (w : Message) :
    (compile M).value n w = (SharedOpening.observe M n w).val := by
  rw [value,compile_run]
  unfold SharedOpening.observe
  split <;> simp_all

theorem compile_guarded_false (M : Machine) (n : ℕ) (w : Message) :
    (compile (guarded M)).value n (false :: w) = [] := by
  rw [compile_value,SharedOpeningProgram.guarded_false]

/-- The clock includes the guard. The step count and any exhaustion
of the remaining budget are retained in the result. -/
theorem compile_guarded_true (M : Machine) (n : ℕ) (w : Message) :
    (compile (guarded M)).run n (true :: w) =
      (M.program.run ((guarded M).fuel n - 1) w).map (Result.prepend none) := by
  have h : 0 < (guarded M).fuel n := by
    simp only [guarded,Machine.fuel]
    positivity
  rw [compile_run,Machine.run]
  change (guardProgram M.program).run ((guarded M).fuel n) _ = _
  conv_lhs => rw [← Nat.sub_add_cancel h,SharedOpeningProgram.guard_run_true]

theorem compile_report (M : Machine) (n : ℕ) (query : Message) {q : ℕ}
    (outcome : Fin (2^q)) :
    SharedOpening.decodeReport ((compile (guarded M)).value n
      (query ++ List.ofFn ((FiniteGateSet.basis q).symm outcome))) =
      SharedOpening.report (guarded M) n query outcome := by
  rw [compile_value]
  rfl

end Clock
end OwfCommit.CircuitBoolean
