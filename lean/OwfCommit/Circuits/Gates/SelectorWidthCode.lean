import OwfCommit.OneWayness.FairTapeMachine
import OwfCommit.OneWayness.InverterGateError

/-! Executable arithmetic for the actual pooled inverter tape width. -/
namespace OwfCommit.SelectorWidthCode

open FairTapeMachine PooledInverterSynthesis

open private OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.constant OwfCommit.HonestTapeCost.Poly.mono
  OwfCommit.HonestTapeCost.Poly.pow from OwfCommit.Trees.HonestTapeCost
open private OwfCommit.ProtocolGrid.lengthCode OwfCommit.ProtocolGrid.depth_power_le from OwfCommit.Trees.ProtocolGrid

private abbrev polyAdd := @OwfCommit.HonestTapeCost.Poly.add
private abbrev polyMul := @OwfCommit.HonestTapeCost.Poly.mul
private abbrev polyConst := OwfCommit.HonestTapeCost.Poly.constant
private abbrev polyMono := @OwfCommit.HonestTapeCost.Poly.mono
private abbrev polyPow := @OwfCommit.HonestTapeCost.Poly.pow

private def Bounded (P : WidthProgram) : Prop :=
  Polynomial (fun n => (P.execute n).1) ∧ Polynomial (fun n => (P.execute n).2)

private theorem input : Bounded .input := by
  exact ⟨⟨1, 1, by simp [WidthProgram.execute]⟩, ⟨1, 1, by simp [WidthProgram.execute]⟩⟩

private theorem literal (a : ℕ) : Bounded (.literal a) := ⟨polyConst a, polyConst (a+1)⟩

private theorem add {P Q : WidthProgram} (p : Bounded P) (q : Bounded Q) : Bounded (.add P Q) :=
  ⟨polyAdd p.1 q.1, polyAdd (polyAdd (polyAdd (polyAdd p.2 q.2) p.1) q.1) (polyConst 1)⟩

private theorem mul {P Q : WidthProgram} (p : Bounded P) (q : Bounded Q) : Bounded (.mul P Q) :=
  ⟨polyMul p.1 q.1, polyAdd (polyAdd p.2 q.2)
    (polyMul (polyAdd p.1 (polyConst 1)) (polyAdd q.1 (polyConst 1)))⟩

private theorem maximum {P Q : WidthProgram} (p : Bounded P) (q : Bounded Q) : Bounded (.max P Q) :=
  ⟨polyMono (polyAdd p.1 q.1) fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..),
    (add p q).2⟩

private theorem subtract {P Q : WidthProgram} (p : Bounded P) (q : Bounded Q) : Bounded (.sub P Q) :=
  ⟨polyMono p.1 (fun _ => Nat.sub_le ..), (add p q).2⟩

private theorem divide {P Q : WidthProgram} (p : Bounded P) (q : Bounded Q) : Bounded (.ceilDiv P Q) := by
  constructor
  · refine polyMono p.1 fun n => ?_
    simp only [WidthProgram.execute, WidthProgram.ceiling_result]
    by_cases zero : (Q.execute n).1 = 0
    · simp [zero]
    · simpa [ShiftedTargetHash.compressionCopies] using
        ShiftedTargetHash.compressionCopies_le (n := (P.execute n).1)
          (d := (Q.execute n).1+1) (e := 1) (by omega)
  · exact polyAdd (polyAdd p.2 q.2)
      (polyMono (polyMul (polyMul (polyConst 3) (polyAdd p.1 (polyConst 1)))
        (polyAdd (polyAdd p.1 q.1) (polyConst 1))) fun n =>
          WidthProgram.ceiling_cost (P.execute n).1 (Q.execute n).1)

private theorem logarithm {P : WidthProgram} (p : Bounded P) : Bounded (.log2 P) := by
  constructor
  · refine polyMono p.1 fun n => ?_
    simp only [WidthProgram.execute, WidthProgram.log_result]
    exact Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
  · exact polyAdd p.2 (polyMono (polyMul (polyConst 3) (polyPow (polyAdd p.1 (polyConst 1)) 2))
      fun n => WidthProgram.log_cost (P.execute n).1)

private theorem branch {P Q Y N : WidthProgram} (p : Bounded P) (q : Bounded Q)
    (y : Bounded Y) (z : Bounded N) : Bounded (.ifLt P Q Y N) := by
  have ite_le (n : ℕ) (value : ℕ × ℕ → ℕ) :
      value (if (P.execute n).1 < (Q.execute n).1 then Y.execute n else N.execute n) ≤
        value (Y.execute n) + value (N.execute n) := by
    split <;> omega
  refine ⟨polyMono (polyAdd y.1 z.1) (fun n => ite_le n Prod.fst), ?_⟩
  exact polyAdd (add p q).2 (polyMono (polyAdd y.2 z.2) (fun n => ite_le n Prod.snd))

private theorem levelsBound (n : ℕ) : 7^Nat.clog 2 n ≤ (2*(n+1))^3 := by
  calc
    _ ≤ 8^Nat.clog 2 n := Nat.pow_le_pow_left (by decide) _
    _ = (2^Nat.clog 2 n)^3 := by rw [show (8 : ℕ) = 2^3 from rfl, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (OwfCommit.ProtocolGrid.depth_power_le n) _

private theorem levels : Bounded (.pow7 (.log2 .input)) := by
  have base : Polynomial (fun n => n+1) := ⟨1,1,by simp⟩
  have power : Polynomial (fun n => 7^Nat.clog 2 n) :=
    polyMono (polyPow (polyMul (polyConst 2) base) 3) levelsBound
  constructor
  · simpa only [WidthProgram.execute, WidthProgram.log_result, WidthProgram.septenaryPower_result] using power
  · refine polyAdd (logarithm input).2 (polyMono (polyMul (polyConst 16) power) fun n => ?_)
    simpa only [WidthProgram.execute, WidthProgram.log_result] using
      WidthProgram.septenaryPower_cost (Nat.clog 2 n)

/-- Its only length-dependent input besides `n` is the public padded hash width. -/
def arithmetic (root : WidthProgram) : WidthProgram :=
  let h : WidthProgram := .log2 .input
  let normalSize := WidthProgram.mul (.mul .input (.pow7 h)) (.add root (.literal 1))
  let normalTest := WidthProgram.add (.max (.literal 1680) h) (.mul (.literal 37) h)
  let components := WidthProgram.ifLt normalTest .input normalSize (.literal 1)
  let repetitions := WidthProgram.max (.literal 1) (.mul h h)
  .add (.log2 components) (.log2 repetitions)

private theorem arithmetic_bounded {root : WidthProgram} (bound : Bounded root) :
    Bounded (arithmetic root) := by
  let h := logarithm input
  exact add (logarithm (branch (add (maximum (literal 1680) h) (mul (literal 37) h)) input
      (mul (mul input levels) (add bound (literal 1))) (literal 1)))
    (logarithm (maximum (literal 1) (mul h h)))

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F) (f : FunctionFamily d)

theorem width_formula (n : ℕ) :
    let h := Nat.clog 2 n
    width I f n = Nat.clog 2 (if max 1680 h + 37*h < n then n*7^h*(F.width n+1) else 1) +
      Nat.clog 2 (max 1 (h*h)) := by
  change Nat.clog 2 ((ProtocolGrid.schedule I.wire f).componentsPred n+1) +
      Nat.clog 2 ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1) = _
  rw [ProtocolGrid.repetitionCount]
  have alternative : (ProtocolGrid.schedule I.wire f).componentsPred n+1 =
      if ThresholdParameters.output n 0 < n then n*7^ThresholdParameters.depth n*(F.width n+1) else 1 := by
    split
    · exact ProtocolGrid.components_normal I.wire f n ‹_›
    · simp [ProtocolGrid.schedule, OwfCommit.ProtocolGrid.lengthCode, (by assumption : ¬ ThresholdParameters.output n 0 < n)]
  rw [alternative]
  simp only [SequentialSoundness.logSquaredRounds, ThresholdParameters.output, ThresholdParameters.k,
    ThresholdParameters.depth, Nat.sub_zero, pow_two]
  rfl

/-- Compile the real schedule's tape length from one uniform generator of
the padded target-hash input width. The classical image code is unused. -/
def compile (root : WidthCode F.width) (hashWidth : Polynomial F.width) : WidthCode (width I f) where
  program := arithmetic root.program
  result n := by
    have param : (root.program.execute n).1 = F.width n := root.result n
    rw [width_formula I f n]
    simp only [arithmetic, WidthProgram.execute, WidthProgram.log_result,
      WidthProgram.septenaryPower_result, param]
    split <;> rfl
  polynomial := (arithmetic_bounded ⟨by simpa only [root.result] using hashWidth, root.polynomial⟩).2

/-- The known base input size bound also bounds the padded target-hash input. -/
theorem padded_polynomial (hashInput : Polynomial F.input) : Polynomial F.width :=
  polyMono (polyMul input.1 hashInput) fun n =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses n))

def compileOfInputBound (root : WidthCode F.width) (hashInput : Polynomial F.input) :
    WidthCode (width I f) := compile I f root (padded_polynomial hashInput)

/-- The padded length is itself assembled from the base hash input and
output length programs, via the actual compression-copy formula. -/
def paddedCode (inCode : WidthCode F.input) (outCode : WidthCode F.output)
    (hashInput : Polynomial F.input) : WidthCode F.width where
  program := .mul (.ceilDiv .input (.sub inCode.program outCode.program)) inCode.program
  result n := by
    have inp := inCode.result n
    have out := outCode.result n
    simp only [WidthProgram.execute, WidthProgram.ceiling_result, inp, out]
    rfl
  polynomial := by
    have a : Bounded inCode.program := ⟨by simpa only [inCode.result] using hashInput, inCode.polynomial⟩
    have b : Bounded outCode.program := ⟨polyMono hashInput (fun n =>
      (outCode.result n).trans_le (F.compresses n).le), outCode.polynomial⟩
    exact (mul (divide input (subtract a b)) a).2

def compileOfHashCode (inCode : WidthCode F.input) (outCode : WidthCode F.output)
    (hashInput : Polynomial F.input) : WidthCode (width I f) :=
  compileOfInputBound I f (paddedCode inCode outCode hashInput) hashInput

/-- Install the shared width controller on the raw registered inverter code.
The instrument, workspace and local gate certificates refer to the same run. -/
noncomputable def attach {B : Backend} (inCode : WidthCode F.input) (outCode : WidthCode F.output)
    (hashInput : Polynomial F.input) {J : NativeSenderOpening.Interpreter}
    {reflectionFor : ∀ u : J.Program, NativeCHVCompiler.Reflection (I := I) (f := f) J u}
    {ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
      CHVIdealBound.LowerBound (I := I) (f := f) cfg δ}
    {u : J.Program} {sign : Bool} {k a : ℕ}
    (S : InverterGateError.LocalCompilation I f J reflectionFor ideal
      (fun w => original B (fun n => d n+w n)) u sign k a) :
    InverterGateError.LocalCompilation I f J reflectionFor ideal (augmented B d) u sign k a where
  code precision := ⟨compileOfHashCode I f inCode outCode hashInput, S.code precision⟩
  workspace := S.workspace
  copy := S.copy
  idealCopy := S.idealCopy
  actualCopy := S.actualCopy
  localBudget := S.localBudget

end OwfCommit.SelectorWidthCode
