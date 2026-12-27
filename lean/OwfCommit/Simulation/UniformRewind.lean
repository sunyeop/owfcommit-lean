import OwfCommit.Simulation.Implementation.ApproximateSimulator

/-! Generate the rewind command list from three physical stages. The list
builder reuses the original forward stream and constructs its adjoint by
flipping the direction bit while reversing the stream. -/
namespace OwfCommit.UniformRewind

open ClassicalInteraction GuessCircuitCost Matrix SimulatorCost VerifiedSimulation
open HamiltonianProtocol RewindCircuit SequentialSoundness VerifierSimulation
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator
set_option quotPrecheck false
set_option maxHeartbeats 350000

inductive Stage where
  | dilation
  | matchPhase
  | zeroPhase

/-- One stage's program and its own generation and execution charges. A logical
command may represent a longer physical word. The execution charge covers
one use in either direction. The register dimension is arbitrary. -/
structure StageOutput (G : GateSet) (w : ℕ) where
  word : List (Step G w)
  generation : ℕ
  execution : ℕ
  word_length_le : word.length ≤ execution

private structure Buffer (α : Type) where
  word : List (α × Bool)
  visits : ℕ

private def prepend {α : Type} : List (α × Bool) → Buffer α → Buffer α
  | [], tail => tail
  | cmd :: rest, tail =>
    let result := prepend rest tail
    ⟨cmd :: result.word, result.visits + 1⟩

private def reverseFlip {α : Type} : List (α × Bool) → Buffer α → Buffer α
  | [], tail => tail
  | cmd :: rest, tail => reverseFlip rest ⟨(cmd.1,!cmd.2) :: tail.word,tail.visits+1⟩

private theorem prepend_word {α : Type} (l : List (α × Bool)) (tail : Buffer α) :
    (prepend l tail).word = l ++ tail.word := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [prepend, ih]

private theorem prepend_visits {α : Type} (l : List (α × Bool)) (tail : Buffer α) :
    (prepend l tail).visits = tail.visits + l.length := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [prepend, ih, Nat.add_assoc]

private theorem reverseFlip_word {α : Type} (l : List (α × Bool)) (tail : Buffer α) :
    (reverseFlip l tail).word = (l.reverse.map fun s => (s.1,!s.2)) ++ tail.word := by
  induction l generalizing tail with
  | nil => rfl
  | cons s l ih => simp [reverseFlip, ih, List.reverse_cons, List.map_append, List.append_assoc]

private theorem reverseFlip_visits {α : Type} (l : List (α × Bool)) (tail : Buffer α) :
    (reverseFlip l tail).visits = tail.visits + l.length := by
  induction l generalizing tail with
  | nil => rfl
  | cons s l ih =>
    simp only [reverseFlip, ih, List.length_cons]
    omega

/-- Assemble the rewind solely from instruction data. The final forward
segment is the original list, and the inverse is built onto its suffix. -/
def assembleData {α : Type} (F M Z : List (α × Bool)) : List (α × Bool) × ℕ :=
  let out := prepend F (prepend M (reverseFlip F (prepend Z ⟨F,0⟩)))
  (out.word,out.visits)

theorem assembleData_word {α : Type} (F M Z : List (α × Bool)) :
    (assembleData F M Z).1 = F ++ M ++ (F.reverse.map fun s => (s.1,!s.2)) ++ Z ++ F := by
  simp only [assembleData, prepend_word, reverseFlip_word, List.append_assoc]

theorem assembleData_visits {α : Type} (F M Z : List (α × Bool)) :
    (assembleData F M Z).2 = 2*F.length + M.length + Z.length := by
  simp only [assembleData, prepend_visits, reverseFlip_visits]
  omega

/-- Call each stage generator once. The final forward segment is the cached
forward list, and the inverse is built directly onto the following suffix. -/
def generate {G : GateSet} {w : ℕ} (emit : Stage → StageOutput G w) : StageOutput G w :=
  let f := emit .dilation
  let m := emit .matchPhase
  let z := emit .zeroPhase
  let out := assembleData f.word m.word z.word
  { word := out.1
    generation := f.generation + m.generation + z.generation + out.2
    execution := 3*f.execution + m.execution + z.execution
    word_length_le := by
      rw [assembleData_word]
      simp only [List.length_append, List.length_map, List.length_reverse]
      have hf := f.word_length_le
      have hm := m.word_length_le
      have hz := z.word_length_le
      omega }

theorem generate_word {G : GateSet} {w : ℕ} (emit : Stage → StageOutput G w) :
    (generate emit).word = (emit .dilation).word ++ (emit .matchPhase).word ++
      backward (emit .dilation).word ++ (emit .zeroPhase).word ++ (emit .dilation).word := assembleData_word ..

theorem generate_length {G : GateSet} {w : ℕ} (emit : Stage → StageOutput G w) :
    (generate emit).word.length = 3*(emit .dilation).word.length + (emit .matchPhase).word.length +
      (emit .zeroPhase).word.length := by
  rw [generate_word]
  simp only [List.length_append, backward, List.length_map, List.length_reverse]
  omega

theorem generate_generation {G : GateSet} {w : ℕ} (emit : Stage → StageOutput G w) :
    (generate emit).generation = (emit .dilation).generation + (emit .matchPhase).generation +
      (emit .zeroPhase).generation + (2*(emit .dilation).word.length + (emit .matchPhase).word.length +
      (emit .zeroPhase).word.length) := by
  simp only [generate, assembleData_visits]

theorem generate_execution {G : GateSet} {w : ℕ} (emit : Stage → StageOutput G w) :
    (generate emit).execution = 3*(emit .dilation).execution + (emit .matchPhase).execution +
      (emit .zeroPhase).execution := rfl

/-- Charge the stage generators once, the metered list builder, and all five
executions. The stage execution bounds may include work below the logical alphabet. -/
theorem generate_cost_le {G : GateSet} {w : ℕ} (emit : Stage → StageOutput G w) :
    (generate emit).generation + (generate emit).execution ≤
      5*((emit .dilation).generation + (emit .dilation).execution) +
      2*((emit .matchPhase).generation + (emit .matchPhase).execution) +
      2*((emit .zeroPhase).generation + (emit .zeroPhase).execution) := by
  rw [generate_generation, generate_execution]
  have hf := (emit .dilation).word_length_le
  have hm := (emit .matchPhase).word_length_le
  have hz := (emit .zeroPhase).word_length_le
  omega

noncomputable section

open private OwfCommit.SZKApproximateWord.Substitution.norm_unitary_le_one
  OwfCommit.SZKApproximateWord.Substitution.product_error from OwfCommit.Simulation.Implementation.ApproximateWord

def referenceStage {G : GateSet} {d : ℕ} {C : Circuit d} (K : Code G C) : Stage → List (Step G (d*C.workspace))
  | .dilation => K.dilation
  | .matchPhase => K.matchPhase
  | .zeroPhase => K.zeroPhase

def errorSum (error : Stage → ℝ) := 3*error .dilation + error .matchPhase + error .zeroPhase

private theorem append_error {G H : GateSet} {w : ℕ} (a b : List (Step G w)) (a' b' : List (Step H w))
    {ea eb : ℝ} (ha : ‖run a' - run a‖ ≤ ea) (hb : ‖run b' - run b‖ ≤ eb) :
    ‖run (a' ++ b') - run (a ++ b)‖ ≤ ea+eb := by
  rw [run_append, run_append]
  have actual := OwfCommit.SZKApproximateWord.Substitution.norm_unitary_le_one (run b') (run_unitary b')
  have ideal := OwfCommit.SZKApproximateWord.Substitution.norm_unitary_le_one (run a) (run_unitary a)
  exact (OwfCommit.SZKApproximateWord.Substitution.product_error _ _ _ _ actual ideal).trans
    ((add_le_add hb ha).trans_eq (add_comm _ _))

/-- Whole-stage error bounds suffice. The forward approximation enters three
times, including its literal reverse-and-flip adjoint. -/
theorem generate_error {G H : GateSet} {d : ℕ} {C : Circuit d} (K : Code G C)
    (emit : Stage → StageOutput H (d*C.workspace)) (error : Stage → ℝ)
    (accurate : ∀ s, ‖run (emit s).word - run (referenceStage K s)‖ ≤ error s) :
    ‖run (generate emit).word - run K.word‖ ≤ errorSum error := by
  have hf : ‖run (emit .dilation).word - run K.dilation‖ ≤ error .dilation := accurate .dilation
  have hm : ‖run (emit .matchPhase).word - run K.matchPhase‖ ≤ error .matchPhase := accurate .matchPhase
  have hz : ‖run (emit .zeroPhase).word - run K.zeroPhase‖ ≤ error .zeroPhase := accurate .zeroPhase
  have adj : ‖run (backward (emit .dilation).word) - run (backward K.dilation)‖ ≤ error .dilation := by
    simpa only [run_backward, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] using hf
  have bound := append_error _ _ _ _ hf
    (append_error _ _ _ _ hm (append_error _ _ _ _ adj (append_error _ _ _ _ hz hf)))
  rw [generate_word, Code.word]
  simp only [List.append_assoc]
  exact bound.trans_eq (by unfold errorSum; ring)

/-- External reference and purification registers carry identity throughout
the emitted code and do not change the whole-word bound. -/
theorem generate_error_withReference {G H : GateSet} {d : ℕ} {C : Circuit d} (K : Code G C)
    (emit : Stage → StageOutput H (d*C.workspace)) (error : Stage → ℝ)
    (accurate : ∀ s, ‖run (emit s).word - run (referenceStage K s)‖ ≤ error s) (r p : ℕ) :
    ‖clm (extend p (extend r (run K.word - run (generate emit).word)))‖ ≤ errorSum error := by
  let E := run K.word - run (generate emit).word
  calc
    _ ≤ ‖clm (extend r E)‖ := SZKApproximateWord.norm_clm_extend_le p _
    _ ≤ ‖clm E‖ := SZKApproximateWord.norm_clm_extend_le r _
    _ ≤ _ := by
      change ‖run K.word - run (generate emit).word‖ ≤ _
      rw [norm_sub_rev]
      exact generate_error K emit error accurate

section Native

open SZKApproximateRepeats

variable {A : NativePrograms} {G H : GateSet} {P : BitProtocol} (B : Backend A G P)

abbrev idealCircuit (V : A.Verifier) (J : Round) := B.faithfulDilation.round V P J.n J.h J.graph J.d J.i

abbrev dimension (V : A.Verifier) (J : Round) := J.d * (idealCircuit B V J).workspace

/-- The three stage generators can target any logical register dimension.
Their accuracy is certified against the entire corresponding ideal block. -/
structure Generator where
  emit : ∀ (V : A.Verifier) (J : Round), Stage → StageOutput H (dimension B V J)
  error : A.Verifier → Round → Stage → ℝ
  accurate : ∀ V J s, ‖run (emit V J s).word - run (referenceStage (B.code V J) s)‖ ≤ error V J s

namespace Generator

variable {B} (D : Generator (H := H) B)

def emitted (V : A.Verifier) (J : Round) : StageOutput H (dimension B V J) := generate (D.emit V J)

def roundAt (V : A.Verifier) (J : Round) : Instrument Unit J.d :=
  SZKApproximateRound.instrument (idealCircuit B V J) (D.emitted V J).word

theorem round_gap (V : A.Verifier) (J : Round) :
    RoundGap (idealCircuit B V J).instrument (D.roundAt V J) (2*errorSum (D.error V J)) := by
  intro r ρ T hρ tr hT hc
  exact SZKApproximateRound.effect_gap (idealCircuit B V J) (B.code V J) (D.emitted V J).word
    (generate_error_withReference (B.code V J) (D.emit V J) (D.error V J) (D.accurate V J)) r ρ T hρ tr hT hc

def rounds : RoundFamily A := fun V Q n h graph d i =>
  if Q = P then D.roundAt V ⟨n,h,graph,d,i⟩
  else (B.faithfulDilation.round V Q n h graph d i).instrument

theorem rounds_at (V : A.Verifier) (J : Round) :
    D.rounds V P J.n J.h J.graph J.d J.i = D.roundAt V J := by
  simp [rounds]

/-- A convenient per-stage precision which pays for the five-stage output
and the conversion from vector error to a joint tested probability. -/
def stageTolerance (n : ℕ) : ℝ := (1/2 : ℝ)^n / 10

theorem error_budget_of_uniform (bound : ∀ V J s, D.error V J s ≤ stageTolerance J.n)
    (V : A.Verifier) (J : Round) : 2*errorSum (D.error V J) ≤ (1/2 : ℝ)^J.n := by
  have hf := bound V J .dilation
  have hm := bound V J .matchPhase
  have hz := bound V J .zeroPhase
  unfold errorSum stageTolerance at *
  linarith only [hf,hm,hz]

/-- Plug the genuine emitted channel into the existing sampled-honest
hybrid, without a word-level simulation premise for the actual compiler. -/
theorem guarantee (budget : ∀ V J, 2*errorSum (D.error V J) ≤ (1/2 : ℝ)^J.n) :
    Guarantee A B.faithfulDilation D.rounds P := by
  intro V c l
  refine ⟨fun n => (1/2 : ℝ)^n,
    half_pow_negligible_linear (rounds := id) (Filter.Eventually.of_forall fun _ => le_rfl), ?_⟩
  intro n X _ i
  let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
  rw [D.rounds_at V J]
  intro r ρ T hρ tr hT hc
  exact (D.round_gap V J r ρ T hρ tr hT hc).trans (budget V J)

theorem relation_secure {K R} (reduction : ArgumentReduction.WitnessPreservingReduction K R)
    {M : SenderSemantics} (hide : StatisticallyHiding M.execution P)
    (budget : ∀ V J, 2*errorSum (D.error V J) ≤ (1/2 : ℝ)^J.n) :
    SourceSimulator.SecureWith (R := R) (CompiledViews.model reduction (schedule A D.rounds).model) P id :=
  SZKApproximateRepeats.relation_secure A B.faithfulDilation D.rounds P reduction hide (D.guarantee budget)

/-- The only new clock premise bounds the production and execution of each
of the three stage programs. Each supplied execution cost covers its logical
word length and can charge the underlying qubit instructions. -/
def StageBudget : Prop :=
  ∀ V, ∃ c k : ℕ, ∀ J s, (D.emit V J s).generation + (D.emit V J s).execution ≤ c*J.size^k

def roundCost (V : A.Verifier) (J : Round) : ℕ :=
  B.other V J + ((D.emitted V J).generation + (D.emitted V J).execution)

def clock (V : A.Verifier) (n h : ℕ) (graph : Graph h) (d : ℕ) : ℕ :=
  ∑ i : Fin (logSquaredRounds n), D.roundCost V ⟨n,h,graph,d,i⟩

theorem clock_polynomial (stageBudget : D.StageBudget) : SimulatorCost.Polynomial id D.clock := by
  intro V
  obtain ⟨a,k,ha⟩ := B.polynomial V
  obtain ⟨b,l,hb⟩ := stageBudget V
  refine ⟨a+9*b,max k (2+l),fun n h graph d => ?_⟩
  let R := size n h d
  let J (i : Fin (logSquaredRounds n)) : Round := ⟨n,h,graph,d,i⟩
  have pos : 1 ≤ R := by dsimp [R, size]; omega
  have count : logSquaredRounds n ≤ R^2 :=
    (logSquaredRounds_le n).trans (Nat.pow_le_pow_left (by dsimp [R, size]; omega) _)
  have other : (∑ i, B.other V (J i)) ≤ B.clock V n h graph d := by
    unfold Backend.clock
    apply Finset.sum_le_sum
    intro i _
    unfold Backend.overhead
    dsimp only [J]
    omega
  have localCost (i : Fin (logSquaredRounds n)) :
      (D.emitted V (J i)).generation + (D.emitted V (J i)).execution ≤ 9*(b*R^l) := by
    have h := generate_cost_le (D.emit V (J i))
    have hf := hb (J i) .dilation
    have hm := hb (J i) .matchPhase
    have hz := hb (J i) .zeroPhase
    change (D.emitted V (J i)).generation + (D.emitted V (J i)).execution ≤ _ at h
    change (D.emit V (J i) .dilation).generation + (D.emit V (J i) .dilation).execution ≤ b*R^l at hf
    change (D.emit V (J i) .matchPhase).generation + (D.emit V (J i) .matchPhase).execution ≤ b*R^l at hm
    change (D.emit V (J i) .zeroPhase).generation + (D.emit V (J i) .zeroPhase).execution ≤ b*R^l at hz
    omega
  have total : (∑ i, ((D.emitted V (J i)).generation + (D.emitted V (J i)).execution)) ≤
      R^2*(9*(b*R^l)) := by
    calc
      _ ≤ ∑ _ : Fin (logSquaredRounds n), 9*(b*R^l) :=
        Finset.sum_le_sum (fun i _ => localCost i)
      _ = logSquaredRounds n*(9*(b*R^l)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ count
  calc
    D.clock V n h graph d =
        (∑ i, B.other V (J i)) +
          (∑ i, ((D.emitted V (J i)).generation + (D.emitted V (J i)).execution)) := by
      simp only [clock, roundCost, J, Finset.sum_add_distrib]
    _ ≤ a*R^k + R^2*(9*(b*R^l)) := Nat.add_le_add (other.trans (ha n h graph d)) total
    _ = a*R^k + (9*b)*R^(2+l) := by rw [pow_add]; ring
    _ ≤ _ := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _)))

theorem sourceClock_polynomial {K R} (reduction : ArgumentReduction.WitnessPreservingReduction K R)
    (stageBudget : D.StageBudget) :
    SourceSimulator.Polynomial id (SourceSimulator.registerClock reduction D.clock).time :=
  (SourceSimulator.registerClock reduction D.clock).polynomial (D.clock_polynomial stageBudget)

end Generator
end Native
end

end OwfCommit.UniformRewind
