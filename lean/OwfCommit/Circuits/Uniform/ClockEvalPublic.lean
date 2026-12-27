import OwfCommit.Circuits.Uniform.ClockEvalPrefix

/-!
# Exact scope of the public-parameter interface

The finite program can read `n` from `1^n 0 w` and is clocked by `n`.
The circuit is selected by `n` and receives just `w` via its padded
prefix. This file proves both directions, allowing arbitrary tail length.
We also separate this convention from giving a finite program just `w`
and allowing `n` to affect only its external fuel.
-/
namespace OwfCommit.CircuitBoolean.Clock

open StackProgramCode (Word)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine Result)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack)
open WordAlgorithmTotal (report output)
open GateArithmeticTable (room index)

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

/- Use strictly increasing padded widths. Counting the smaller widths
recovers the parameter from the width alone, independently of the bits. -/
private def recover (s : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i : Fin m, if s i.val < m then 1 else 0

private theorem recover_eq {s : ℕ → ℕ} (strict : StrictMono s) (n : ℕ) :
    recover s (s n) = n := by
  have bound : n ≤ s n := strict.id_le n
  simp only [recover,strict.lt_iff_lt]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then (1 : ℕ) else 0),← Finset.sum_filter]
  have e : (Finset.range (s n)).filter (fun i => i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp [e]

private theorem recover_computes {s : ℕ → ℕ}
    (S : Computes id (digits id) (digits s)) {Y : Type} {r m : Y → ℕ} {u : Y → Word}
    (F : Fits r u) (M : Computes r u (digits m)) :
    Computes r u (digits fun y => recover s (m y)) := by
  apply WordAlgorithmSum.sum F M (f := fun y i => if s i.val < m y then 1 else 0)
  have R := room F M
  have I := index F M
  let j := fun i : WordAlgorithmLoop.Range m => i.2.val
  have width := I.seq ((S.restrict j).raise (size R I))
  exact WordAlgorithmSum.testLt R width (GateArithmeticTable.lift F M M)
    (number R 1) (number R 0)

/-- A semantic bound on the relevant prefix together with ordinary
polynomial computation on polynomially bounded arguments. No algorithm
for the bound itself is required. -/
def PrefixRoutine (f : ℕ → Message → Option Result) : Prop :=
  (∃ t, Poly id t ∧ ∀ n w, f n (w.take (t n)) = f n w) ∧
  ∀ {Y : Type} {r n : Y → ℕ} {u w : Y → Word}, Fits r u →
    Computes r u (digits n) → Computes r u w →
    Computes r u (fun y => report (f (n y) (w y)))

theorem prefix_routine (C : Clock) : PrefixRoutine C.run :=
  ⟨⟨C.limit,C.limit_poly,fun n _ => C.run_agree n (by simp)⟩,C.report_computes⟩

variable {f : ℕ → Message → Option Result}

/-- The grid simulation is applied at width `n + c*(n+1)^k + 1`.
The resulting circuit family is then generated at those widths only.
The extra `n` makes the width invertible even for a constant bound. -/
theorem of_prefix_routine (h : PrefixRoutine f) : ∃ C : Clock, C.run = f := by
  obtain ⟨⟨t,⟨c,k,bound⟩,agree⟩,post⟩ := h
  let l := fun n : ℕ => n + c*(n+1)^k
  let s := fun n => l n + 1
  have strict : StrictMono s := by
    intro i j lt
    exact Nat.succ_lt_succ (Nat.add_lt_add_of_lt_of_le lt
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ lt.le) k)))
  have U : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have L : Computes id (digits id) (digits l) :=
    plus U (identity _ _) (WordAlgorithmMul.fuel U (identity _ _) c k)
  have S : Computes id (digits id) (digits s) := plus U L (number U 1)
  have F : Fits List.length (id : Message → Message) := self _
  have W := MachineNP.Prepare.decode F (identity _ _)
  have N := recover_computes S F (WordAlgorithmLength.length F)
  obtain ⟨A,G,emit,correct⟩ := (of_computes (post F N W)).direct
  have layout : Computes id (digits id) (fun m => (A m).encode) :=
    WordAlgorithmInvoke.computes G U (self _) emit
  have packet := WordAlgorithmPair.mk U L (S.seq ((layout.restrict s).raise (size U S)))
  obtain ⟨B,generated⟩ := WordAlgorithmRelease.machine packet (fits_of_computes packet U)
  let C : Clock := ⟨l,fun n => A (s n),B,generated⟩
  refine ⟨C,?_⟩
  funext n w
  let z := pad (l n) w
  have width : z.length = s n := pad_length ..
  have enough : t n ≤ l n := (bound n).trans (Nat.le_add_left ..)
  change read (CircuitNP.decode ((A (s n)).run z)) = f n w
  rw [← width,correct,read_report,id_eq,width,recover_eq strict]
  change f n (CircuitNP.decode (pad (l n) w)) = f n w
  rw [decode_pad,← agree n (w.take (l n)),List.take_take,min_eq_left enough,agree]

theorem prefix_iff (g : ℕ → Message → Option Result) :
    (∃ C : Clock, C.run = g) ↔ PrefixRoutine g := by
  exact ⟨by rintro ⟨C,rfl⟩; exact C.prefix_routine,of_prefix_routine⟩

private theorem trim_header (M : Machine) (n : ℕ) (w : Message) :
    M.run n (pack n (w.take (M.fuel n))) = M.run n (pack n w) := by
  apply AdaptiveCompilerScope.Input.run_take
  have e (v : Message) : pack n v = (ones n ++ [false]) ++ v := by simp [pack]
  simp only [e,List.take_append,List.take_take,min_eq_left (Nat.sub_le ..)]

/-- Even a partial program on a size-prefixed input can be compiled.
The simulated instruction count and timeout are exact. -/
theorem of_packed_machine (M : Machine) :
    ∃ C : Clock, ∀ n w, C.run n w = M.run n (pack n w) := by
  suffices h : PrefixRoutine (fun n w => M.run n (pack n w)) by
    obtain ⟨C,e⟩ := of_prefix_routine h
    exact ⟨C,fun n w => congrFun (congrFun e n) w⟩
  refine ⟨⟨M.fuel,(self id).fuel M,trim_header M⟩,?_⟩
  intro Y r n u w F N W
  exact (WordAlgorithmTotal.machine F M (WordAlgorithmPair.mk F N W) N).1

/-- Equivalence at the level of the serialized result. The finite
evaluator on the right always terminates and can return a timeout report. -/
theorem public_report_iff (g : ℕ → Message → Option Result) :
    (∃ C : Clock, C.run = g) ↔
    ∃ M : Machine, ∀ n w, Outputs M n (pack n w) (report (g n w)) := by
  constructor
  · rintro ⟨C,rfl⟩
    exact C.raw_machine
  rintro ⟨M,ok⟩
  apply of_prefix_routine
  refine ⟨⟨M.fuel,(self id).fuel M,?_⟩,?_⟩
  · intro n w
    obtain ⟨a,left,first⟩ := ok n (w.take (M.fuel n))
    obtain ⟨b,right,last⟩ := ok n w
    rw [trim_header,right] at left
    have eq := Option.some.inj left
    subst b
    rw [← read_report (g n (w.take (M.fuel n))),← first,last,read_report]
  · intro Y r n u w F N W
    have key := WordAlgorithmPair.mk F N W
    exact key.seq (WordAlgorithmInvoke.computes M
      (fits_of_computes key F) (size F N) (fun y => ok (n y) (w y)))

theorem public_value_iff (g : ℕ → Message → Message) :
    (∃ C : Clock, C.value = g) ↔
    ∃ M : Machine, ∀ n w, Outputs M n (pack n w) (g n w) := by
  constructor
  · rintro ⟨C,rfl⟩
    exact C.value_machine
  rintro ⟨M,ok⟩
  obtain ⟨C,eq⟩ := of_packed_machine M
  refine ⟨C,?_⟩
  funext n w
  obtain ⟨a,success,out⟩ := ok n w
  rw [value,eq,success]
  exact out

/-- Here both models see exactly the same self-describing query. -/
theorem self_describing_iff (g : ℕ → Message → Message) :
    (∃ C : Clock, ∀ n w, C.value n (pack n w) = g n w) ↔
    ∃ M : Machine, ∀ n w, Outputs M n (pack n w) (g n w) := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨M,ok⟩ := C.self_describing_value
    exact ⟨M,fun n w => h n w ▸ ok n w⟩
  rintro ⟨M,ok⟩
  refine ⟨compile M,fun n w => ?_⟩
  obtain ⟨a,success,out⟩ := ok n w
  rw [value,compile_run,success]
  exact out

/-- Without the size header, the equivalence would be false. A successful
run on a fixed word persists at higher fuel, whereas a uniform generator
can change its output with the parity of the public parameter. -/
theorem hidden_parameter_separation :
    ∃ C : Clock, (∀ n w, C.run n w = some ⟨[decide (n % 2 = 0)],1⟩) ∧
      ∀ (M : Machine) w k, ∃ n ≥ k, C.value n w ≠ output (M.run n w) := by
  let g := fun (n : ℕ) (_ : Message) => some (Result.mk [decide (n % 2 = 0)] 1)
  have localRun : PrefixRoutine g := by
    refine ⟨⟨_,const id 0,fun _ _ => rfl⟩,?_⟩
    intro Y r n u w F N _
    have parity := WordAlgorithmSum.modulo F N (number F 2)
    have bit := WordAlgorithmPredicate.natEq F parity (number F 0)
    exact WordAlgorithmPair.mk F (number F 1) bit
  obtain ⟨C,eq⟩ := of_prefix_routine localRun
  refine ⟨C,fun n w => congrFun (congrFun eq n) w,?_⟩
  intro M w k
  by_contra! h
  have even := h (2*k) (by omega)
  have odd := h (2*k+1) (by omega)
  simp [value,eq,g] at even odd
  cases success : M.run (2*k) w with
  | none => simp [success,output] at even
  | some a =>
    have stay : M.run (2*k+1) w = some a :=
      M.program.run_more_fuel success (StackProgramCompose.monotone M (Nat.le_succ _))
    rw [success] at even
    rw [stay] at odd
    have clash := even.trans odd.symm
    simp at clash

end OwfCommit.CircuitBoolean.Clock
