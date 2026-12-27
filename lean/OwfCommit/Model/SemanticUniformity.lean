import OwfCommit.Recording.Estimates.CandidateDilationObstruction

/-!
# Pointwise gate bounds do not imply uniform generation

At each length the target uses at most one X gate on an otherwise blank register. A
diagonal argument gives a family whose success probabilities differ from those of every
fixed generator by at least one half at infinitely many lengths.
-/
namespace OwfCommit.SemanticUniformity
open ClassicalInteraction UniformWordMachine UniformInverter FiniteGateSet
open Filter Matrix
open scoped ENNReal

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private def instructionCode {S L : Type} :
    Instruction S L → Unit ⊕ (L ⊕ ((S × Bool × L) ⊕ ((S × L × L × L) ⊕ (Bool × L))))
  | .halt => .inl ()
  | .jump j => .inr (.inl j)
  | .push s b j => .inr (.inr (.inl (s,b,j)))
  | .pop s x y z => .inr (.inr (.inr (.inl (s,x,y,z))))
  | .emit b j => .inr (.inr (.inr (.inr (b,j))))

private theorem instructionCode_injective {S L : Type} :
    Function.Injective (instructionCode (S := S) (L := L)) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [instructionCode]

private instance {S L : Type} [Finite S] [Finite L] : Finite (Instruction S L) :=
  Finite.of_injective instructionCode instructionCode_injective

private def programCode (P : Program) :
    Σ s l : ℕ, Fin (l+1) → Instruction (Fin (s+1)) (Fin (l+1)) :=
  ⟨P.extraStacks,P.extraLabels,fun i => P.table[i.val]'i.isLt⟩

/-- Finite instruction tables form a countable type. -/
theorem program_countable : Countable Program := by
  apply Function.Injective.countable (f := programCode)
  rintro ⟨s,l,p⟩ ⟨t,k,q⟩ eq
  have hs := congrArg Sigma.fst eq
  change s = t at hs
  subst t
  have hl := congrArg (fun x => x.2.1) eq
  change l = k at hl
  subst k
  have same : (fun i : Fin (l+1) => p[i.val]'i.isLt) = fun i : Fin (l+1) => q[i.val]'i.isLt := by
    simpa only [programCode,Sigma.mk.injEq,heq_eq_eq,true_and] using eq
  have ht := Vector.ext (fun i h => congrFun same (⟨i,h⟩ : Fin (l+1)))
  subst q
  rfl

/-- Adding a polynomial clock preserves countability. -/
theorem machine_countable : Countable Machine := by
  let _ := program_countable
  apply Function.Injective.countable (f := fun M : Machine => (M.program,M.coefficient,M.degree))
  rintro ⟨p,c,k⟩ ⟨q,d,l⟩ eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

abbrev Code := QuantumCode (fun _ => 0)

/-- The quantum code has a fixed finite generator, mode and readout.
The quantum input is empty, so the only query is the security length. -/
theorem code_countable : Countable Code := by
  let _ := machine_countable
  apply Function.Injective.countable (f := fun C : Code =>
    (C.machine,C.layout.flag,C.layout.first, decide (C.mode = .chronological)))
  rintro ⟨m,⟨flag,first⟩,mode,h⟩ ⟨m',⟨flag',first'⟩,mode',h'⟩ eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,eq⟩ := eq
  cases mode <;> cases mode' <;> simp_all

def pointReadout : Readout := ⟨0,1⟩

private instance : Nonempty Code :=
  ⟨⟨copyMachine,pointReadout,.chronological,⟨0,0,fun _ => by simp⟩⟩⟩

noncomputable section

def prediction (C : Code) (n : ℕ) : ℝ :=
  (((C.execute n (fun _ => false)).map Option.isSome) true).toReal

def value (b : Bool) : ℝ := if b then 1 else 0

/-- Assign each predictor an unbounded set of lengths and choose the target bit there to
make the absolute error at least one half. -/
theorem diagonal {C : Type} [Countable C] [Nonempty C] (predict : C → ℕ → ℝ) :
    ∃ target : ℕ → Bool, ∀ c : C, ∃ᶠ n in atTop, 1/2 ≤ |predict c n - value (target n)| := by
  classical
  obtain ⟨enum,onto⟩ := exists_surjective_nat C
  refine ⟨fun n => decide (predict (enum (Nat.unpair n).1) n ≤ 1/2),?_⟩
  intro c
  obtain ⟨i,rfl⟩ := onto c
  apply frequently_atTop.mpr
  intro k
  let n := Nat.pair i k
  refine ⟨n,Nat.right_le_pair i k,?_⟩
  change 1/2 ≤ |predict (enum i) n - value (decide (predict (enum (Nat.unpair n).1) n ≤ 1/2))|
  rw [show (Nat.unpair n).1 = i by simp [n]]
  by_cases low : predict (enum i) n ≤ 1/2
  · simp only [low,decide_true,value,ite_true]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · simp only [low,decide_false,value,Bool.false_eq_true,ite_false,sub_zero]
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- A Boolean target defeats every uniform code with empty image input at infinitely many
security parameters. -/
theorem exists_target : ∃ target : ℕ → Bool,
    ∀ C : Code, ∃ᶠ n in atTop, 1/2 ≤ |prediction C n - value (target n)| := by
  let _ := code_countable
  exact diagonal prediction

/-- At size `n` the target only writes the success flag of the original
inverter readout. The candidate register, when read, contains zeros. -/
def pointBlock (n : ℕ) (b : Bool) : GateStream.Block :=
  ⟨n+1,if b then [stepOf (.x 0)] else [],[],[]⟩

private def pointBits (n : ℕ) (b : Bool) : Bits (n+1) :=
  Function.update (fun _ => false) 0 b

private theorem point_born (n : ℕ) (b : Bool) :
    born (blockWord .chronological (pointBlock n b)) = PMF.pure (basis (n+1) (pointBits n b)) := by
  ext j
  obtain ⟨bits,rfl⟩ := (basis (n+1)).surjective j
  rw [born_apply,PMF.pure_apply]
  cases b
  · have zero : pointBits n false = fun _ => false := Function.update_eq_self _ _
    rw [zero]
    simp only [pointBlock,blockWord,Bool.false_eq_true,ite_false,List.nil_append,SimulatorCost.run,zeroBasis,
      Matrix.one_apply,(basis (n+1)).injective.eq_iff]
    split <;> simp
  · simp only [pointBlock,blockWord,ite_true,List.append_nil,SimulatorCost.run,Matrix.one_mul,
      step_forward,zeroBasis,x_entry,pointBits,Bool.not_false,(basis (n+1)).injective.eq_iff]
    split <;> simp

@[simp] theorem pointBlock_success (n : ℕ) (b : Bool) :
    CandidateDilationObstruction.successProbability .chronological pointReadout n (pointBlock n b) = value b := by
  have fit : pointReadout.Fits n (n+1) := by
    change 0 < n+1 ∧ 1+n ≤ n+1 ∧ (0 < 1 ∨ 1+n ≤ 0)
    omega
  have fit' : pointReadout.Fits n (pointBlock n b).qubits := fit
  simp only [CandidateDilationObstruction.successProbability,runBlock,ite_eq_left fit',point_born,PMF.pure_map]
  change ((PMF.pure ((pointReadout.read n (n+1) (basis (n+1) (pointBits n b))).isSome)) true).toReal = _
  rw [Readout.read_basis pointReadout fit]
  have zero : (⟨pointReadout.flag,fit.1⟩ : Fin (n+1)) = 0 := Fin.ext rfl
  rw [zero,pointBits,Function.update_self]
  cases b <;> simp [PMF.pure_apply,value]

/-- Each member has an empty circuit or one X gate. For every fixed code the error in
success probability reaches at least one half at arbitrarily large lengths. -/
theorem exists_pointwise_family : ∃ blocks : ℕ → GateStream.Block,
    (∀ n, ∃ b, blocks n = pointBlock n b) ∧
    (∀ C : Code, ∃ᶠ n in atTop,
      1/2 ≤ |prediction C n - CandidateDilationObstruction.successProbability .chronological pointReadout n (blocks n)|) := by
  obtain ⟨target,miss⟩ := exists_target
  refine ⟨fun n => pointBlock n (target n),fun n => ⟨target n,rfl⟩,?_⟩
  intro C
  simpa only [pointBlock_success] using miss C

end
end OwfCommit.SemanticUniformity
