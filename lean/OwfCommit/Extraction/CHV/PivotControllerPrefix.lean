import OwfCommit.Extraction.CHV.PivotController
import OwfCommit.Machines.ReversibleTransducerLogic

/-! On the triangular row domain the serialized request has a constant
header and the original coherent suffix bits in wire order. -/
namespace OwfCommit.CHVPivotControllerPrefix

open ClassicalInteraction InteractiveHashing SimulatorCost FiniteGateSet
open CHVPivotController NPRowCodec ReversibleTransducerLogic
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NPRowCodec.exchanges from OwfCommit.Arguments.Provers.RowCodec

private theorem exchanges_append (t u : Transcript) :
    OwfCommit.NPRowCodec.exchanges (t++u) =
      OwfCommit.NPRowCodec.exchanges t ++ OwfCommit.NPRowCodec.exchanges u := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨sent,received⟩
    simp [OwfCommit.NPRowCodec.exchanges,List.append_assoc,ih]

def header (n j : ℕ) (t : Transcript) (pos w : ℕ) : Message :=
  [false,true,false] ++ encodeNat (j+1) ++ GateStream.unary n ++ encodeNat (t.length+1) ++
    OwfCommit.NPRowCodec.exchanges t ++ [false] ++ List.replicate (pos+(w+1)) true ++ [false] ++
    List.replicate pos false ++ [true]

theorem triangular_prefix {w : ℕ} (n j : ℕ) (t : Transcript) (pos : ℕ) (row : Bits w) :
    nextPrefix n j t (encodeRow pos row) = header n j t pos w ++ List.ofFn row := by
  simp [nextPrefix,extendHistory,encodeTranscript,exchanges_append,OwfCommit.NPRowCodec.exchanges,
    GraphWire.frame,encodeRow,header,List.append_assoc]

/-- For the scheduled IH prompt, all coherent receiver rows pass the
same native guard once the earlier exchanges pass their checks. -/
theorem triangular_prompt_guard (checks : ExchangeGrammar.ExchangeRules) (t : Transcript)
    (nextRounds free pos : ℕ) (atPrompt : t.length = checks.length)
    (row : Bits (free+nextRounds)) :
    ExchangeGrammar.valid (checks ++ ExchangeGrammar.rowRules (nextRounds+1) free pos)
      (extendHistory t (encodeRow pos row)) = ExchangeGrammar.valid checks t := by
  rw [extendHistory,ExchangeGrammar.valid_append _ _ _ _ atPrompt]
  simp [ExchangeGrammar.rowRules,ExchangeGrammar.valid,ExchangeGrammar.ExchangeRule.accepts]

private def wireClauses {p w : ℕ} (headBits : Bits p) (j : Fin (p+w)) : List (Test w) :=
  if h : j.val < p then
    if headBits ⟨j.val,h⟩ then [⟨[],by simp⟩] else []
  else
    [⟨[(⟨j.val-p,by have fit := j.isLt; omega⟩,true)],by simp⟩]

private theorem wireClauses_exact {p w : ℕ} (headBits : Bits p) (row : Bits w) (j : Fin (p+w)) :
    eval (wireClauses headBits j) row = Fin.append headBits row j := by
  unfold wireClauses
  by_cases h : j.val < p
  · have same : Fin.castAdd w (⟨j.val,h⟩ : Fin p) = j := Fin.ext rfl
    have read := Fin.append_left headBits row (⟨j.val,h⟩ : Fin p)
    rw [same] at read
    rw [dite_eq_left h,read]
    cases headBits ⟨j.val,h⟩ <;> simp [eval,Test.eval]
  · let b : Fin w := ⟨j.val-p,by have fit := j.isLt; omega⟩
    have same : Fin.natAdd p b = j := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt h))
    have read := Fin.append_right headBits row b
    rw [same] at read
    rw [dite_eq_right h,read]
    simp [eval,Test.eval,b]

/-- The header is written using X gates, and its suffix is copied from
the existing row register. Gate selection never depends on its values. -/
def prefixWord {q p w : ℕ} (L : Layout q w (p+w)) (headBits : Bits p) :=
  word L (wireClauses headBits)

theorem prefixWord_length {q p w : ℕ} (L : Layout q w (p+w)) (headBits : Bits p) :
    (prefixWord L headBits).length ≤ 10*(p+w) := by
  have count (j : Fin (p+w)) : (wireClauses headBits j).length ≤ 1 := by
    unfold wireClauses
    split
    · split <;> simp
    · simp
  have arity (j : Fin (p+w)) (t : Test w) (inWord : t ∈ wireClauses headBits j) : t.literals.length ≤ 1 := by
    unfold wireClauses at inWord
    split at inWord
    · split at inWord <;> simp_all
    · simp_all
  calc
    _ ≤ 10 * ∑ j, (wireClauses headBits j).length := word_length L _ 1 arity
    _ ≤ 10 * ∑ _ : Fin (p+w), 1 := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ => count j)
    _ = _ := by simp

theorem prefixWord_output {q p w : ℕ} (L : Layout q w (p+w)) (headBits : Bits p) (x : Bits q)
    (j : Fin (p+w)) :
    apply L (wireClauses headBits) x (L.output j) =
      xor (x (L.output j)) (Fin.append headBits (read L x) j) := by
  rw [apply_output,wireClauses_exact]

open scoped Classical in
theorem prefixWord_entry {q p w : ℕ} (L : Layout q w (p+w)) (headBits : Bits p) (x y : Bits q) :
    run (prefixWord L headBits) (basis q y) (basis q x) =
      if y = apply L (wireClauses headBits) x then 1 else 0 := entry L _ y x

end OwfCommit.CHVPivotControllerPrefix
