import OwfCommit.Circuits.Uniform.ClockEval

/-!
# Reading an unbounded message with an explicit public size

The initial stack holds `1^n 0 w`. A fixed finite program splits off
the header, computes a limit from that header, and copies only that many
cells of the tail. It can halt with the remaining tail still on the
input stack. No polynomial bound on the length of `w` is required.
-/
namespace OwfCommit.CircuitBoolean.Clock

open StackProgramCode StackProgramUnary StackProgramBranches
open StackProgramLower (init)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair)
open WordAlgorithmTotal (report)

local infixr:62 " ▷ₛ " => StackProgramCode.seq
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

private def echoHeader : Proc := unaryLoop 1 (out ℕ true)

private theorem echo_run {n : ℕ} {v : Word} {σ : Mem} (src : σ 1 = pack n v) :
    Runs echoHeader σ (wr σ 1 v) (ones n) (2*n+1) := by
  induction n generalizing σ with
  | zero => exact repeat_zero src
  | succ n ih =>
    have rest := ih (σ := wr σ 1 (pack n v)) (wr_self ..)
    rw [wr_twice] at rest
    rw [cons_ones,show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    have head : σ 1 = true :: pack n v := by rw [src,pack,cons_ones,List.cons_append]; rfl
    exact unary_more head (out_run _ true) rest

private def copyOne : Proc := branch 0 (fun b => b.elim (idle ℕ) (out ℕ))

private theorem one_run {w : Word} {σ : Mem} (src : σ 0 = w) :
    Runs copyOne σ (wr σ 0 w.tail) (w.take 1) 2 := by
  cases w with
  | nil =>
    rw [List.tail_nil,same_empty src]
    exact branch_empty src (idle_run _)
  | cons b w => exact branch_pop src (out_run _ b)

private def copyPrefix : Proc := unaryLoop 1 copyOne

private theorem copy_run {t : ℕ} {w : Word} {σ : Mem} (clock : σ 1 = ones t) (src : σ 0 = w) :
    ∃ τ, Runs copyPrefix σ τ (w.take t) (3*t+1) := by
  induction t generalizing σ w with
  | zero => exact ⟨σ,repeat_empty clock⟩
  | succ t ih =>
    rw [cons_ones] at clock
    have start := one_run (σ := wr σ 1 (ones t)) (w := w) (by simp [src])
    obtain ⟨τ,rest⟩ := ih (σ := wr (wr σ 1 (ones t)) 0 w.tail) (w := w.tail)
      (by simp) (wr_self ..)
    refine ⟨τ,?_⟩
    rw [show 3*(t+1)+1 = 2+(3*t+1)+1 by omega,
      show w.take (t+1) = w.take 1 ++ w.tail.take t by cases w <;> simp]
    exact unary_more clock start rest

/-- Only the limit computation runs on a bounded register. The source
tail is never copied, traversed, or erased by that computation. -/
theorem clip_machine {t : ℕ → ℕ} (T : Computes id (digits id) (digits t)) :
    ∃ M : Machine, ∀ n w, Outputs M n (pack n w) (pack n (w.take (t n))) := by
  have F : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have q := WordAlgorithmJoin.size F T
  obtain ⟨time,p,action⟩ := WordAlgorithmPair.mk F (identity _ _) T
  obtain ⟨B,H⟩ := action 1 2 (by decide)
  have unary := ((const id 2).mul (self id)).add (const id 1)
  have copying := ((const id 3).mul q).add (const id 1)
  obtain ⟨a,b,budget⟩ :=
    (unary.add (p.add (unary.add ((const id 1).add copying)))).add (const id 1)
  obtain ⟨P,compile⟩ := WordAlgorithmFinite.lower_nat
    (move 0 1 ▷ₛ B ▷ₛ echoHeader ▷ₛ out ℕ false ▷ₛ copyPrefix)
  refine ⟨⟨P,a,b⟩,fun n w => ?_⟩
  let σ := init (0 : ℕ) (pack n w)
  let τ := wr (wr σ 0 w) 1 (ones n)
  have first := WordAlgorithmPair.split_run (σ := σ) (s := 0) (k := 1)
    (n := n) (t := w) (by decide) (by simp [σ,init]) (by simp [σ,init])
  have free : Vacant τ 2 := by
    intro i hi
    simp [τ,σ,init,show i ≠ 1 by omega,show i ≠ 0 by omega]
  have counted := H n τ (wr_self ..) free
  let υ := wr τ 1 (pack n (ones (t n)))
  have emitted := echo_run (σ := υ) (n := n) (v := ones (t n)) (wr_self ..)
  obtain ⟨ρ,copied⟩ := copy_run (σ := wr υ 1 (ones (t n))) (w := w) (t := t n)
    (wr_self ..) (by simp [υ,τ])
  have all := first.thenDo (counted.thenDo
    (emitted.thenDo ((out_run _ false).thenDo copied)))
  obtain ⟨ans,h,e⟩ := compile all
  exact ⟨ans,P.run_more_fuel h (budget n),e⟩

variable (C : Clock)

/-- A postprocessor receives a bounded word. Its own input length is
paid for by the polynomial clock of the prefix machine. -/
theorem prefix_machine (f : ℕ → Message → Message)
    (post : ∀ {Y : Type} {r n : Y → ℕ} {u w : Y → Word},
      Fits r u → Computes r u (digits n) → Computes r u w →
      Computes r u (fun y => f (n y) (w y)))
    (agree : ∀ n w, f n (w.take (C.limit n)) = f n w) :
    ∃ M : Machine, ∀ n w, Outputs M n (pack n w) (f n w) := by
  let p := fun y : ℕ × Message => y.1
  let u := pair p Prod.snd
  let r := fun y => (u y).length
  have F : Fits r u := self _
  have code := post F (WordAlgorithmPair.head F) (WordAlgorithmPair.tail F)
  obtain ⟨A,front⟩ := clip_machine C.limit_uniform
  obtain ⟨B,back⟩ := WordAlgorithmRelease.machine code (fits_of_computes code F)
  obtain ⟨M,H⟩ := StackProgramCompose.compose A B
  refine ⟨M,fun n w => ?_⟩
  rw [← agree n w]
  exact H (front n w) (back (n,w.take (C.limit n)))

/-- A single finite-stack evaluator for any query length. The evaluator
halts successfully even when the simulated query times out. -/
theorem raw_machine : ∃ M : Machine, ∀ n w,
    Outputs M n (pack n w) (report (C.run n w)) := by
  apply C.prefix_machine (fun n w => report (C.run n w)) C.report_computes
  intro n w
  exact congrArg report (C.run_agree n (by simp))

theorem value_machine : ∃ M : Machine, ∀ n w,
    Outputs M n (pack n w) (C.value n w) := by
  apply C.prefix_machine C.value C.value_computes
  intro n w
  rw [value,value,C.run_agree n (w := w.take (C.limit n)) (v := w) (by simp)]

private theorem take_pack (n t : ℕ) (w : Message) :
    (pack n (w.take t)).take t = (pack n w).take t := by
  have e (v : Message) : pack n v = (ones n ++ [false]) ++ v := by simp [pack]
  simp only [e,List.take_append,List.take_take,min_eq_left (Nat.sub_le ..)]

/-- On a domain where the query itself begins with `1^n 0`, the
evaluator needs no additional header and preserves the original input. -/
theorem self_describing_machine : ∃ M : Machine, ∀ n w,
    Outputs M n (pack n w) (report (C.run n (pack n w))) := by
  apply C.prefix_machine (fun n w => report (C.run n (pack n w)))
  · intro Y r n u w F N W
    exact C.report_computes F N (WordAlgorithmPair.mk F N W)
  · intro n w
    exact congrArg report (C.run_agree n (take_pack ..))

theorem self_describing_value : ∃ M : Machine, ∀ n w,
    Outputs M n (pack n w) (C.value n (pack n w)) := by
  apply C.prefix_machine (fun n w => C.value n (pack n w))
  · intro Y r n u w F N W
    exact C.value_computes F N (WordAlgorithmPair.mk F N W)
  · intro n w
    rw [value,value,C.run_agree n (take_pack n (C.limit n) w)]

end OwfCommit.CircuitBoolean.Clock
