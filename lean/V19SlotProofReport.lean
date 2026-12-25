import V19SlotProofPlan
import V19GaugeProofRead
import V19SlotProofToggle

/-! A reversible computation which writes its answer to a new suffix
gives a single exact measured word. -/
namespace OwfCommit.V19SlotProofReport

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet V19GaugeProof
open V19SZKPhaseToggle V19FiniteFlagPhase
open V19CoherentProofPad (zeros)
open V19CanonicalFlagCoordinates (basis_append_val)
open scoped Classical
open private OwfCommit.V19GateStreamPaddingObservation.run_cast from V19GateStreamPaddingObservation
open private OwfCommit.V19FiniteFlagPhase.execPerm
  OwfCommit.V19FiniteFlagPhase.execPerm_apply from V19FiniteFlagPhase

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {q n d m : ℕ}

abbrev Code (q n : ℕ) := List (Toggle (Fin (q+n)))
abbrev state (i : Fin (2^q)) := (basis q).symm i

def word (L : Code q n) : V19SharedOpening.Word (2^q) (2^q) where
  env := n
  blank := ⟨fun i => finProdFinEquiv (i,0), by
    intro i j h
    exact congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  gates := (pow_add 2 q n ▸ reversibleWord L)

theorem short (L : Code q n) (space : n ≤ m) (time : L.length ≤ m) : Short m (word L) := by
  have len {a b : ℕ} (e : a = b) (x : List (Step gates a)) :
      (e ▸ x : List (Step gates b)).length = x.length := by subst b; rfl
  refine ⟨fun i => rfl,space,?_⟩
  change (pow_add 2 q n ▸ reversibleWord L : List (Step gates (2^q*2^n))).length ≤ m
  rw [len,reversibleWord_length]
  exact time

private theorem pair (i : Fin (2^q)) (b : Fin (2^n)) :
    Fin.cast (pow_add 2 q n) (basis _ (Fin.append (state i) (state b))) =
      finProdFinEquiv (i,b) := by
  apply Fin.ext
  simp only [Fin.val_cast,basis_append_val,state,Equiv.apply_symm_apply]
  change i.val*2^n+b.val = b.val+2^n*i.val
  ring

private theorem pair_eq {i j : Fin (2^q)} {a b : Bits n} :
    Fin.append (state i) a = Fin.append (state j) b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    refine ⟨(basis q).symm.injective (funext fun x => ?_),funext fun x => ?_⟩
    · simpa only [Fin.append_left] using congrFun h (Fin.castAdd n x)
    · simpa only [Fin.append_right] using congrFun h (Fin.natAdd q x)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem reports (L : Code q n) (e : Fin d ↪ Fin (2^q)) (out : Fin d → Fin (2^q))
    (report : Fin d → Bits n)
    (effect : ∀ i, execute L (Fin.append (state (e i)) (zeros n)) =
      Fin.append (state (out i)) (report i)) : Reports (word L) e out report := by
  intro b i x
  change V19CoherentProofPad.slice (word L) (basis n b) x (e i) = _
  rw [V19CoherentProofPad.slice,V19AdaptiveVerifierBranch.wordKraus_entry]
  change run (pow_add 2 q n ▸ reversibleWord L : List (Step gates (2^q*2^n)))
    (finProdFinEquiv (x,basis n b)) (finProdFinEquiv (e i,0)) = _
  rw [← pair,← pair,OwfCommit.V19GateStreamPaddingObservation.run_cast,reversibleWord_exact]
  simp only [V19SZKPhaseColumns.column,Equiv.permCongr_apply,Equiv.symm_apply_apply,
    OwfCommit.V19FiniteFlagPhase.execPerm_apply,
    show state (0 : Fin (2^n)) = zeros n from V19CoherentProofPad.unzero n,
    show state (basis n b) = b from Equiv.symm_apply_apply _ _,
    effect,Equiv.apply_eq_iff_eq,pair_eq,ite_and]

end
end OwfCommit.V19SlotProofReport
