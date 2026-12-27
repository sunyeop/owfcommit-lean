import OwfCommit.Circuits.Gates.SelectorWidthCode
import Mathlib.Tactic.DeriveCountable

/-! A bound on the hash lengths is not an implementation of the selector
width. This file concerns the input interface alone. The example assumes
neither security nor efficient evaluation of its synthetic hash family. -/
namespace OwfCommit.SelectorMassWidth

open Filter PublicHashKey FairTapeMachine PooledInverterSynthesis
open InverterValidExecution NativeSenderOpening NativeCHVCompiler
noncomputable section

set_option maxHeartbeats 1200000
set_option quotPrecheck false

deriving instance Countable for FairTapeMachine.Instruction

private def encodeProgram (P : CounterProgram) :
    Σ r l : ℕ, Fin (l+1) → Instruction (Fin (r+1)) (Fin (l+1)) :=
  ⟨P.registers,P.labels,P.table⟩

private instance : Countable CounterProgram := by
  apply Function.Injective.countable (f := encodeProgram)
  rintro ⟨r,l,t⟩ ⟨r',l',t'⟩ h
  have hr := congrArg Sigma.fst h
  change r = r' at hr
  subst r'
  have hl := congrArg (fun x => x.2.1) h
  change l = l' at hl
  subst l'
  have ht : t = t' := by simpa only [encodeProgram,Sigma.mk.injEq,heq_eq_eq,true_and] using h
  subst t'
  rfl

deriving instance Countable for FairTapeMachine.WidthProgram

private def inputSize (bit : ℕ → Bool) (n : ℕ) : ℕ :=
  if bit n then 2*n+5 else n+2

private def exampleFamily (bit : ℕ → Bool) : NativeTargetHash.Family where
  input := inputSize bit
  output _ := 1
  compresses n := by simp only [inputSize]; split <;> omega
  Key _ := Bits 0
  keygen _ := PMF.uniformOfFintype (Bits 0)
  hash _ _ _ := fun _ => false
  Attack := Unit
  Memory _ _ := Unit
  first _ _ := PMF.pure ((fun _ _ => false),())
  second _ _ _ _ _ _ := PMF.pure none

private def exampleIndex (bit : ℕ → Bool) : Index (exampleFamily bit) where
  length _ := 0
  index _ := Equiv.refl _
  uniform _ := PermutationDecoder.map_uniform (Equiv.refl (Bits 0))

private def baseWidth (n : ℕ) : ℕ :=
  let h := Nat.clog 2 n
  Nat.clog 2 (n*7^h*(n+3)) + Nat.clog 2 (max 1 (h*h))

private theorem doubleClog {m : ℕ} (hm : 0 < m) :
    Nat.clog 2 (2*m) = Nat.clog 2 m + 1 := by
  rw [Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ 2*m)]
  congr 2
  omega

private theorem selectorBit (bit : ℕ → Bool) {d : ℕ → ℕ} (f : FunctionFamily d)
    (n : ℕ) (h : ThresholdParameters.output n 0 < n) :
    width (exampleIndex bit) f n = baseWidth n + (if bit n then 1 else 0) := by
  have pos : 0 < n := (ThresholdParameters.output_pos n 0).trans h
  have gap : n ≤ (exampleFamily bit).input n - (exampleFamily bit).output n := by
    change n ≤ inputSize bit n - 1
    unfold inputSize
    split <;> omega
  have hw : (exampleFamily bit).width n = inputSize bit n := by
    unfold NativeTargetHash.Family.width NativeTargetHash.Family.copies
    rw [ShiftedTargetHash.compressionCopies_eq_one pos gap,one_mul]
    rfl
  have normal : max 1680 (Nat.clog 2 n) + 37*(Nat.clog 2 n) < n := by
    simpa only [ThresholdParameters.output,ThresholdParameters.k,ThresholdParameters.depth,Nat.sub_zero] using h
  rw [SelectorWidthCode.width_formula]
  simp only [normal,ite_true,hw,inputSize,baseWidth]
  cases bit n
  · simp
  · simp only [ite_true]
    have hmul : n * 7 ^ Nat.clog 2 n * (2*n+5+1) = 2*(n * 7 ^ Nat.clog 2 n * (n+3)) := by ring
    rw [hmul,doubleClog (by positivity)]
    omega

/-- The selector width can be polynomially bounded and nevertheless disagree
with each finite width program on infinitely many input lengths. This holds
even with a fixed one-bit output and an empty key. -/
theorem bounded_width_without_program :
    ∃ (F : NativeTargetHash.Family) (I : Index F),
      Polynomial F.input ∧ (∀ n, F.output n = 1 ∧ I.length n = 0) ∧
      ∀ {d : ℕ → ℕ} (f : FunctionFamily d), Polynomial (width I f) ∧
        ∀ P : WidthProgram, ∃ᶠ n in atTop, (P.execute n).1 ≠ width I f n := by
  let _ : Nonempty WidthProgram := ⟨.input⟩
  obtain ⟨enum,onto⟩ := exists_surjective_nat WidthProgram
  let bit := fun n => decide (((enum (Nat.unpair n).1).execute n).1 = baseWidth n)
  have bound : Polynomial (exampleFamily bit).input := by
    refine ⟨5,1,fun n => ?_⟩
    change inputSize bit n ≤ 5*(n+1)^1
    rw [pow_one]
    unfold inputSize
    split <;> omega
  refine ⟨exampleFamily bit, exampleIndex bit, bound, fun _ => ⟨rfl,rfl⟩,?_⟩
  intro d f
  refine ⟨width_polynomial _ _ bound,?_⟩
  intro P
  obtain ⟨i,rfl⟩ := onto P
  obtain ⟨N,hN⟩ := eventually_atTop.mp ThresholdParameters.eventual_normal
  apply frequently_atTop.mpr
  intro m
  let n := Nat.pair i (max N m)
  have large : max N m ≤ n := Nat.right_le_pair i _
  refine ⟨n,(le_max_right _ _).trans large,?_⟩
  rw [selectorBit _ _ _ (hN n ((le_max_left _ _).trans large))]
  have select : (Nat.unpair n).1 = i := by simp [n]
  simp only [bit,select,decide_eq_true_eq]
  split <;> omega

/-- The empty interface concerns the backend type, before any score comparisons. -/
theorem bounded_width_without_taped_program :
    ∃ (F : NativeTargetHash.Family) (I : Index F), Polynomial F.input ∧
      ∀ {d : ℕ → ℕ} (f : FunctionFamily d), Polynomial (width I f) ∧
        ∀ B : Backend, IsEmpty (augmented B d (width I f)).UniformQPT := by
  obtain ⟨F,I,bound,_,miss⟩ := bounded_width_without_program
  refine ⟨F,I,bound,fun f => ⟨(miss f).1,fun B => ⟨fun C => ?_⟩⟩⟩
  let W := (show Taped B _ (width I f) from C).widthCode
  obtain ⟨n,ne⟩ := ((miss f).2 W.program).exists
  exact ne (W.result n)

/-- Extract the width controller that is implicit in the averaged endpoint. -/
def widthOfAverage {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    {f : FunctionFamily d} {J : Interpreter}
    {reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u}
    {ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
      CHVIdealBound.LowerBound (I := I) (f := f) cfg δ}
    {u : J.Program} {sign : Bool} {k a : ℕ} {B : Backend}
    (C : AverageCode I f J reflectionFor ideal (augmented B d) u sign k a) :
    WidthCode (width I f) := (show Taped B d (width I f) from C.code 0).widthCode

end
end OwfCommit.SelectorMassWidth
