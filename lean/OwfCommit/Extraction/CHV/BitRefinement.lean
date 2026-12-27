import OwfCommit.Extraction.CHV.PaddedRead
import OwfCommit.Extraction.CHV.HistoryTrace

/-! Reading a retained fine record after the original bit projector.
Matching records recover their original Kraus rows even when the input to
the row was previously recorded or rewound. -/
namespace OwfCommit.CHVBitRefinement
open ClassicalInteraction Matrix HeavyParentInstrument CHVFullSpaceNode CHVGlobalPadding
open scoped Classical
noncomputable section

theorem fine_binary {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (s : Workspace P) (b : Bool) :
    select P s * binaryProjector P b = if binary P s = b then select P s else 0 := by
  rw [select,binaryProjector,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases same : i = j
  · subst j
    by_cases own : ((layout P).symm i).2 = s
    · by_cases hit : binary P s = b <;> simp [own,hit]
    · by_cases hit : binary P s = b <;> simp [own,hit]
  · by_cases hit : binary P s = b <;> simp [Matrix.diagonal_apply_ne _ same,hit]

private theorem chain {A B : Type} [Fintype A] [Fintype B] {E : Matrix A B ℂ}
    {L N : Matrix A A ℂ} {K T : Matrix B B ℂ}
    (one : L*E = E*K) (two : N*E = E*T) : (L*N)*E = E*(K*T) := by
  rw [Matrix.mul_assoc,two,← Matrix.mul_assoc,one,Matrix.mul_assoc]

attribute [local instance] CHVGlobalPadding.nodeFintype
variable {memory : ℕ} {Q : Type}
  (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) memory)
  {r k p : ℕ} {q : Q} (node : Node P r k p q)
  (rest : Rest (Slot P r k p q) (depth P node))
local notation "E₀" => nativeInjection P r k p q node rest
local notation "L₀" => (nodeRows P node)

theorem padded_refine (row : Bits (location P r k p q node).width) (s : Workspace L₀) (b : Bool) :
    CHVBlockwise.paddedRead P node (select L₀ s) * CHVPaddedRead.binaryRead P node b *
      nativeGate P r k p q node row * E₀ =
    E₀ * (if binary L₀ s = b then select L₀ s * gate L₀ row else 0) := by
  refine (chain (chain (CHVBlockwise.paddedRead_injection P node rest (select L₀ s))
    (CHVPaddedRead.binaryRead_injection P node rest b))
    (nativeGate_injection P r k p q node row rest)).trans ?_
  rw [fine_binary]
  split_ifs <;> simp

/-- The fine read may follow any preceding normalization or Record operator
that intertwines on the same incoming sector. -/
theorem after_operator (row : Bits (location P r k p q node).width) (s : Workspace L₀) (b : Bool)
    (F : Matrix (Global P r k p q) (Global P r k p q) ℂ) (K : Operator (dim L₀))
    (prior : F * E₀ = E₀ * K) :
    CHVBlockwise.paddedRead P node (select L₀ s) * CHVPaddedRead.binaryRead P node b *
      nativeGate P r k p q node row * F * E₀ =
    E₀ * ((if binary L₀ s = b then select L₀ s * gate L₀ row else 0) * K) := by
  rw [Matrix.mul_assoc _ F,prior,← Matrix.mul_assoc,padded_refine,Matrix.mul_assoc]

end
end OwfCommit.CHVBitRefinement
