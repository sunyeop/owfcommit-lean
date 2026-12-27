import OwfCommit.OneWayness.PooledInverterSynthesis

/-!
# Uniform generation of independent random input bits

A finite width program computes the number of bits to append to an image. The inverter
samples a fresh suffix of that width, then invokes its continuation on the
concatenation. The proof compares inversion probabilities at every security parameter.
-/
namespace OwfCommit.FairTapeMachine

open PooledInverterSynthesis
open scoped ENNReal

open private OwfCommit.HonestTapeCost.Poly.add
  OwfCommit.HonestTapeCost.Poly.mul OwfCommit.HonestTapeCost.Poly.constant from OwfCommit.Trees.HonestTapeCost

/-- Register instructions use unary counters. The zero test, increment, and
nonzero decrement are the elementary operations of this controller. -/
inductive Instruction (Reg Label : Type) where
  | halt (output : Reg)
  | inc (target : Reg) (next : Label)
  | dec (target : Reg) (zero nonzero : Label)

/-- A fixed finite instruction table. Register zero initially holds the unary
security parameter, and execution starts at instruction zero. -/
structure CounterProgram where
  registers : ℕ
  labels : ℕ
  table : Fin (labels + 1) → Instruction (Fin (registers + 1)) (Fin (labels + 1))

namespace CounterProgram

/-- The interpreter returns the output and number of executed instructions.
The bound is an interpreter limit. An execution stops at its first halt. -/
def eval (P : CounterProgram) :
    ℕ → Fin (P.labels + 1) → (Fin (P.registers + 1) → ℕ) → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, pc, regs =>
    let advance := fun next rs => (eval P fuel next rs).map fun (result, steps) => (result, steps + 1)
    match P.table pc with
    | .halt output => some (regs output, 1)
    | .inc target next => advance next (Function.update regs target (regs target + 1))
    | .dec target zero nonzero =>
      if regs target = 0 then advance zero regs
      else advance nonzero (Function.update regs target (regs target - 1))

def run (P : CounterProgram) (fuel n : ℕ) : Option (ℕ × ℕ) :=
  P.eval fuel 0 (fun i => if i = 0 then n else 0)

private theorem eval_steps (P : CounterProgram) (fuel) (pc) (regs)
    {output steps} (h : P.eval fuel pc regs = some (output, steps)) : steps ≤ fuel := by
  induction fuel generalizing pc regs steps with
  | zero => simp [eval] at h
  | succ fuel ih =>
    simp only [eval] at h
    have advance (next rs) (halted : (P.eval fuel next rs).map
        (fun (result, spent) => (result, spent + 1)) = some (output, steps)) : steps ≤ fuel + 1 := by
      obtain ⟨⟨out, spent⟩, hx, heq⟩ := Option.map_eq_some_iff.mp halted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Nat.succ_le_succ (ih _ _ hx)
    split at h
    · cases h
      omega
    · exact advance _ _ h
    · split at h <;> exact advance _ _ h

theorem run_steps (P : CounterProgram) {fuel n output steps}
    (h : P.run fuel n = some (output, steps)) : steps ≤ fuel :=
  P.eval_steps _ _ _ h

end CounterProgram

namespace WidthProgram

/-- Scan and halve the unary counter until it has at most one cell. -/
def log (x : ℕ) : ℕ × ℕ :=
  if h : 2 ≤ x then
    let tail := log ((x+1)/2)
    (tail.1+1, tail.2+3*(x+1))
  else (0, 3*(x+1))
termination_by x
decreasing_by omega

@[simp] theorem log_result (x : ℕ) : (log x).1 = Nat.clog 2 x := by
  rw [log]
  split
  · rw [Nat.clog_of_two_le (by decide : 1 < 2) ‹2 ≤ x›]
    simp only
    rw [log_result ((x+1)/2)]
    rfl
  · exact (Nat.clog_of_right_le_one (by omega) 2).symm
termination_by x
decreasing_by omega

theorem log_cost (x : ℕ) : (log x).2 ≤ 3*(x+1)^2 := by
  rw [log]
  split
  · have ih := log_cost ((x+1)/2)
    have lower : (x+1)/2+1 ≤ x := by omega
    have bound := ih.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left lower 2))
    change (log ((x+1)/2)).2 + 3*(x+1) ≤ 3*(x+1)^2
    rw [show 3*(x+1)^2 = 3*x^2 + 3*(2*x+1) by ring]
    omega
  · simpa only [pow_two] using Nat.mul_le_mul_left 3 (Nat.le_mul_self (x+1))
termination_by x
decreasing_by omega

/-- Repeated multiplication by seven. Its unary cost grows with the output. -/
def septenaryPower : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | e+1 => let p := septenaryPower e; (p.1*7, p.2+8*(p.1+1))

@[simp] theorem septenaryPower_result (e : ℕ) : (septenaryPower e).1 = 7^e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [septenaryPower, pow_succ, ih]

theorem septenaryPower_cost (e : ℕ) : (septenaryPower e).2 ≤ 16*7^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    simp only [septenaryPower, septenaryPower_result, pow_succ]
    have positive : 0 < 7^e := by positivity
    omega

/-- Consume one group of at most `y` cells per iteration. -/
def ceiling (x y : ℕ) : ℕ × ℕ :=
  if h : 0 < x ∧ 0 < y then
    let rest := ceiling (x-y) y
    (rest.1+1, rest.2+3*(x+y+1))
  else (0, 3*(x+y+1))
termination_by x
decreasing_by omega

@[simp] theorem ceiling_result (x y : ℕ) : (ceiling x y).1 = x ⌈/⌉ y := by
  rw [ceiling]
  split
  · rename_i pos
    change (ceiling (x-y) y).1 + 1 = x ⌈/⌉ y
    rw [ceiling_result (x-y) y]
    symm
    apply eq_of_forall_ge_iff
    intro k
    rw [ceilDiv_le_iff_le_mul pos.2]
    cases k with
    | zero => simp [Nat.ne_of_gt pos.1]
    | succ k =>
      simp only [Nat.add_le_add_iff_right]
      rw [ceilDiv_le_iff_le_mul pos.2, Nat.mul_succ]
      omega
  · by_cases hy : y = 0
    · simp [hy]
    · have hx : x = 0 := by omega
      simp [hx]
termination_by x
decreasing_by omega

theorem ceiling_cost (x y : ℕ) : (ceiling x y).2 ≤ 3*(x+1)*(x+y+1) := by
  rw [ceiling]
  split
  · have ih := ceiling_cost (x-y) y
    calc
      _ ≤ 3*x*(x+y+1)+3*(x+y+1) := by
        exact Nat.add_le_add_right (ih.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega))) _
      _ = _ := by ring
  · exact Nat.mul_le_mul_right _ (by omega)
termination_by x
decreasing_by omega

end WidthProgram

/-- A finite arithmetic program. The counter instructions permit arbitrary
uniform width subroutines. The public formula uses the fixed unary primitives. -/
inductive WidthProgram where
  | counter (P : CounterProgram) (coefficient degree : ℕ)
  | input
  | literal (x : ℕ)
  | add (x y : WidthProgram)
  | mul (x y : WidthProgram)
  | max (x y : WidthProgram)
  | sub (x y : WidthProgram)
  | ceilDiv (x y : WidthProgram)
  | log2 (x : WidthProgram)
  | pow7 (x : WidthProgram)
  | ifLt (x y yes no : WidthProgram)

def WidthProgram.execute (code : WidthProgram) (n : ℕ) : ℕ × ℕ :=
  match code with
  | .counter P c k => (P.run (c*(n+1)^k) n).getD (0, c*(n+1)^k)
  | .input => (n, n+1)
  | .literal x => (x, x+1)
  | .add x y =>
    let p := x.execute n; let q := y.execute n
    (p.1+q.1, p.2+q.2+p.1+q.1+1)
  | .mul x y =>
    let p := x.execute n; let q := y.execute n
    (p.1*q.1, p.2+q.2+(p.1+1)*(q.1+1))
  | .max x y =>
    let p := x.execute n; let q := y.execute n
    (Nat.max p.1 q.1, p.2+q.2+p.1+q.1+1)
  | .sub x y =>
    let p := x.execute n; let q := y.execute n
    (p.1-q.1, p.2+q.2+p.1+q.1+1)
  | .ceilDiv x y =>
    let p := x.execute n; let q := y.execute n
    let r := WidthProgram.ceiling p.1 q.1
    (r.1, p.2+q.2+r.2)
  | .log2 x =>
    let p := x.execute n; let q := WidthProgram.log p.1
    (q.1, p.2+q.2)
  | .pow7 x =>
    let p := x.execute n; let q := WidthProgram.septenaryPower p.1
    (q.1, p.2+q.2)
  | .ifLt x y yes no =>
    let p := x.execute n; let q := y.execute n
    let branch := if p.1 < q.1 then yes.execute n else no.execute n
    (branch.1, p.2+q.2+p.1+q.1+1+branch.2)

/-- One program returns `w n` for every `n`, with a polynomial bound on the cost of
computing it. The size of the returned width is bounded separately when sampling the
tape. -/
structure WidthCode (w : ℕ → ℕ) where
  program : WidthProgram
  result : ∀ n, (program.execute n).1 = w n
  polynomial : Polynomial (fun n => (program.execute n).2)

namespace WidthCode

abbrev execute {w : ℕ → ℕ} (W : WidthCode w) := W.program.execute

attribute [simp] result

def ofCounter {w : ℕ → ℕ} (P : CounterProgram) (c k : ℕ)
    (halts : ∀ n, ∃ steps, P.run (c*(n+1)^k) n = some (w n, steps)) : WidthCode w where
  program := .counter P c k
  result n := by obtain ⟨steps, h⟩ := halts n; simp [WidthProgram.execute, h]
  polynomial := by
    refine ⟨c, k, fun n => ?_⟩
    obtain ⟨steps, h⟩ := halts n
    simpa [WidthProgram.execute, h] using P.run_steps h

/-- One counter instruction suffices for the requested unary input length. -/
def unary : WidthCode id := ofCounter ⟨0, 0, fun _ => .halt 0⟩ 1 0 (fun _ => ⟨1, rfl⟩)

end WidthCode

/-- Recursive execution draws one fresh fair bit and writes one cell per step. -/
noncomputable def draw (n : ℕ) : PMF (Bits n) :=
  NativeHonestTree.sampleTuple n (fun _ => PMF.uniformOfFintype Bool)

theorem draw_eq (n : ℕ) : draw n = PMF.uniformOfFintype (Bits n) :=
  MembershipTape.tuple_uniform n

/-- The input word is written in order, followed by the newly sampled suffix. -/
def append {a b : ℕ} (image : Bits a) (tape : Bits b) : Bits (a+b) :=
  Fin.append image tape

theorem append_eq {a b : ℕ} (image : Bits a) (tape : Bits b) :
    append image tape = (TwoPhaseCommitment.splitTape a b).symm (image,tape) := by
  apply (TwoPhaseCommitment.splitTape a b).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (funext fun i => Fin.append_left image tape i)
    (funext fun i => Fin.append_right image tape i)

theorem append_cells {a b : ℕ} (image : Bits a) (tape : Bits b) :
    List.ofFn (append image tape) = List.ofFn image ++ List.ofFn tape :=
  List.ofFn_fin_append image tape

/-- Classical evaluators, quantum inverters and their interpretation before adding fair
suffixes. Every inverter has a polynomial worst-case time bound. -/
structure Backend where
  Classical : (ℕ → ℕ) → Type
  eval : ∀ {d}, Classical d → FunctionFamily d
  Quantum : (ℕ → ℕ) → Type
  execute : ∀ {d}, Quantum d → InverterLaw d
  time : ∀ {d}, Quantum d → ℕ → ℕ
  polynomial : ∀ {d} (q : Quantum d), Polynomial (time q)

/-- One finite code for all lengths. A fair prefix runs a finite width program,
allocates and fills the suffix, then invokes the same following code. -/
inductive Code (B : Backend) : (ℕ → ℕ) → Type where
  | call {d} : B.Quantum d → Code B d
  | fair {d w} : Polynomial d → Polynomial w → WidthCode w →
      Code B (fun n => d n+w n) → Code B d

namespace Code

noncomputable def run {B : Backend} {d : ℕ → ℕ} : Code B d → InverterLaw d
  | .call q => B.execute q
  | .fair _ _ W next => fun n image =>
    (draw (W.execute n).1).bind fun tape =>
      run next n (append image (W.result n ▸ tape))

/-- Cost includes one copied cell per image bit, one draw and write per suffix
bit, and one invocation, in addition to the two interpreters' running times. -/
def cost {B : Backend} {d : ℕ → ℕ} : Code B d → ℕ → ℕ
  | .call q => B.time q
  | .fair _ _ W next => fun n => (W.execute n).2 + d n + 2*(W.execute n).1 + 1 + cost next n

theorem polynomial {B : Backend} {d : ℕ → ℕ} (code : Code B d) : Polynomial code.cost := by
  induction code with
  | call q => exact B.polynomial q
  | fair idSize tapeSize W next ih =>
    let add := @OwfCommit.HonestTapeCost.Poly.add
    let mul := @OwfCommit.HonestTapeCost.Poly.mul
    let constant := OwfCommit.HonestTapeCost.Poly.constant
    simpa only [cost, WidthCode.result] using
      add (add (add (add W.polynomial idSize) (mul (constant 2) tapeSize)) (constant 1)) ih

/-- Conditioned on a fixed image, preprocessing has the same law as averaging the
continuation over every suffix of the computed width. -/
theorem run_fair {B : Backend} {d w : ℕ → ℕ} (hd : Polynomial d) (hw : Polynomial w)
    (W : WidthCode w) (next : Code B (fun n => d n + w n)) (n : ℕ) (image : Bits (d n)) :
    (Code.fair hd hw W next).run n image =
      (PMF.uniformOfFintype (Bits (w n))).bind fun tape => next.run n (append image tape) := by
  simp only [run, draw_eq]
  have transport {p q : ℕ} (h : p = q) (k : Bits q → PMF (Option (Bits n))) :
      (PMF.uniformOfFintype (Bits p)).bind (fun t => k (h ▸ t)) =
        (PMF.uniformOfFintype (Bits q)).bind k := by
    subst q
    rfl
  exact transport (W.result n) (fun tape => next.run n (append image tape))

end Code

/-- The inverter receives the image and can generate fresh fair bits using its own width
programs. -/
noncomputable def original (B : Backend) (d : ℕ → ℕ) : ComputationModel d where
  ClassicalP := B.Classical d
  eval := B.eval
  UniformQPT := Code B d
  run := Code.run

/-- The explicitly taped program supplies the executable width controller.
Its quantum continuation belongs to the same language as the original machine. -/
structure Taped (B : Backend) (d w : ℕ → ℕ) where
  widthCode : WidthCode w
  code : Code B (fun n => d n + w n)

/-- The inverter receives an image with an explicit suffix and includes a program computing
the suffix length. -/
noncomputable def augmented (B : Backend) (d w : ℕ → ℕ) : ComputationModel (fun n => d n+w n) where
  ClassicalP := B.Classical (fun n => d n+w n)
  eval := B.eval
  UniformQPT := Taped B d w
  run q := q.code.run

/-- Compile an explicit suffix into one preprocessing instruction that computes its width,
samples its bits and calls the original continuation. -/
noncomputable def fairInput {B : Backend} {d : ℕ → ℕ} (hd : Polynomial d) :
    FairInput (original B d) (augmented B d) where
  sample _ hw q := .fair hd hw q.widthCode q.code
  run_sample _ hw q n y := by
    simpa only [original, augmented, append_eq] using Code.run_fair hd hw q.widthCode q.code n y

/-- The explicit-tape game first samples the OWF input and then samples an
independent suffix. Preimage verification applies to the original image alone. -/
noncomputable def tapedExperiment {B : Backend} {d w : ℕ → ℕ} (f : FunctionFamily d)
    (q : Taped B d w) (n : ℕ) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Bits n)).bind fun x =>
    (PMF.uniformOfFintype (Bits (w n))).bind fun tape =>
      (q.code.run n (append (f n x) tape)).map fun
        | none => false
        | some x' => decide (f n x' = f n x)) true

/-- The compiled inverter has the same success probability at each length as the experiment
with an independently sampled explicit tape. -/
theorem inversion_eq {B : Backend} {d w : ℕ → ℕ} (hd : Polynomial d) (hw : Polynomial w)
    (f : FunctionFamily d) (q : Taped B d w) :
    inversionProbability f ((original B d).run ((fairInput hd).sample w hw q)) =
      tapedExperiment f q := by
  funext n
  have execute (y : Bits (d n)) : (original B d).run ((fairInput hd).sample w hw q) n y =
      (PMF.uniformOfFintype (Bits (w n))).bind fun tape => q.code.run n (append y tape) :=
    Code.run_fair hd hw q.widthCode q.code n y
  simp only [inversionProbability, tapedExperiment, execute, PMF.map_bind]
  rfl

/-- An OWF secure for the common machine remains secure when its inverter is
given an independently generated fair tape of an executable polynomial width. -/
theorem oneWay_taped {B : Backend} {d w : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (original B d) f) (hw : Polynomial w) (q : Taped B d w) :
    Negligible (tapedExperiment f q) := by
  rw [← inversion_eq hf.outputLength hw]
  exact hf.oneWay _

end OwfCommit.FairTapeMachine
