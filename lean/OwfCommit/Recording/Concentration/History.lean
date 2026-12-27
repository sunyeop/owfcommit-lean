import OwfCommit.Recording.Concentration.Transition

/-! The exact post-measurement state for every scored history. Pair
induction retains both the final sector and all its spectral weights. -/
namespace OwfCommit.EstimateConcentrationHistory

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open EstimateConcentrationSpectrum EstimateConcentrationCoin EstimateConcentrationPlanes EstimateConcentrationTransition
open SourceRootReadout SourceStopExecution
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d e : ℕ} (F : Frame d e) (B : Resolution (effect F))

def last (b : Bool) {n : ℕ} (h : Bits n) : Bool :=
  if hn : 0 < n then h ⟨n-1,by omega⟩ else b

theorem last_tail {n : ℕ} (b : Bool) (h : Bits (n+1)) :
    last b h = last (h 0) (Fin.tail h) := by
  cases n with
  | zero => simp [last]
  | succ n =>
    simp only [last,Nat.zero_lt_succ,↓reduceDIte]
    rfl

/-- A logical input, updated before normalization. -/
def after : (n : ℕ) → Bool → Bits (2*n) → Operator d → Operator d
  | 0, _, _, σ => σ
  | n+1, b, h, σ =>
    after n (Fin.tail h 0) (Fin.tail (Fin.tail h))
      (push (transfer F b (h 0) (Fin.tail h 0)) σ)

theorem after_pos (n : ℕ) (b : Bool) (h : Bits (2*n)) {σ : Operator d} (pos : σ.PosSemidef) :
    (after F n b h σ).PosSemidef := by
  induction n generalizing b σ with
  | zero => exact pos
  | succ n ih => exact ih _ _ (push_pos _ pos)

theorem after_amount (n : ℕ) (b : Bool) (h : Bits (2*n)) (σ : Operator d) (i : Fin d) :
    amount F B i (last b h) (after F n b h σ) =
      weight (B.value i) (2*n) b h * amount F B i b σ := by
  induction n generalizing b σ with
  | zero => simp [after,last,weight]
  | succ n ih =>
    change Bits (2*n+2) at h
    rw [after,last_tail,last_tail,ih,pair_amount]
    simp only [Nat.mul_succ,weight,mul_assoc,mul_comm]

theorem history_load (n : ℕ) (b : Bool) (h : Bits (2*n)) (σ : Operator d) :
    Alternating.history F.P.op F.Q.op (2*n) h (load F b σ) =
      load F (last b h) (after F n b h σ) := by
  induction n generalizing b σ with
  | zero => simp [Alternating.history,after,last]
  | succ n ih =>
    change Bits (2*n+2) at h
    rw [after,last_tail,last_tail]
    change Alternating.history F.P.op F.Q.op (2*n) (Fin.tail (Fin.tail h))
      (F.Q.branch (Fin.tail h 0) (F.P.branch (h 0) (load F b σ))) = _
    rw [pair_load,ih]

theorem history_score (n : ℕ) (h : Bits (2*n)) (σ : Operator d) :
    (branchOperator (alternation (2*n) F.P F.Q) h (F.J * σ * F.Jᴴ)).trace.re =
      ∑ i, weight (B.value i) (2*n) true h * score (B.axis i) σ := by
  rw [alternation_history]
  change (Alternating.history F.P.op F.Q.op (2*n) h (load F true σ)).trace.re = _
  rw [history_load,← amount_sum F B]
  simp only [after_amount]
  simp only [amount,EstimateConcentrationTransition.gram,↓reduceIte,one_mul]

end
end OwfCommit.EstimateConcentrationHistory
