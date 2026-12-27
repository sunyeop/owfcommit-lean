import OwfCommit.Arguments.Initialization.Script
import OwfCommit.Arguments.Implementation.Block
import OwfCommit.Simulation.Coherent.Pad
import OwfCommit.Simulation.Randomness.Init

/-! The observed Kraus matrices of a typed gate block are precisely the
restrictions of its initialized columns to each environment label. -/
namespace OwfCommit.ProverInitializationWord

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open SharedOpening (Word)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open VerifierInputWalk (Steps)
open ProverInstruments (State Action)
open MeasuredGateError (kraus)
open ArgumentImplementationBlock (word)
open ArgumentImplementationPad (slice)
open ProverInitializationScript (Script probe History)
open PreKeyInstrument (measured)
open CoherentSimulationPad (zeros unzero)
open ProverResponseLaw (insert)
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
noncomputable section

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.OpeningCommonLayoutPadding.inner_product from OwfCommit.Opening.OpeningCommonLayoutPadding

def position (p : ℕ) {e : ℕ} (i : Fin (2^e)) : Fin (2^p) ↪ Fin (2^(p+e)) where
  toFun a := pairBasis p e (a,i)
  inj' _ _ h := congrArg Prod.fst ((pairBasis p e).injective h)

theorem position_bits (p : ℕ) {e : ℕ} (i : Fin (2^e)) (j : Fin (2^p)) :
    List.ofFn ((basis _).symm (position p i j)) =
      List.ofFn ((basis _).symm j) ++ List.ofFn ((basis _).symm i) := by
  simp [position,List.ofFn_fin_append]

theorem position_zero (p e : ℕ) (j : Fin (2^p)) :
    List.ofFn ((basis _).symm (position p (e := e) 0 j)) =
      List.ofFn ((basis _).symm j) ++ List.replicate e false := by
  rw [position_bits,unzero]
  exact congrArg (List.append _) (List.ofFn_const _ _)

private theorem cast_run {a b : ℕ} (h : a=b) (g : List (Step gates a)) (i j : Fin b) :
    run (h ▸ g : List (Step gates b)) i j =
      run g (Fin.cast h.symm i) (Fin.cast h.symm j) := by subst b; rfl

theorem columns (p e : ℕ) (g : Steps (p+e)) (i : Fin (2^e)) (a b : Fin (2^p)) :
    kraus (2^p) (2^e) (word p e g).columns i a b =
      (run g * insert (position p (e := e) 0)) (position p i a) b := by
  refine (slice (word p e g) i a b).trans ?_
  change (run (word p e g).gates * insert (word p e g).blank) _ _ = _
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.multiply_insert]
  change run ((pow_add 2 p e) ▸ g : List (Step gates (2^p * 2^e)))
    (finProdFinEquiv (a,i)) (finProdFinEquiv (b,0)) = _
  rw [cast_run,OwfCommit.OpeningCommonLayoutPadding.inner_product,
    OwfCommit.OpeningCommonLayoutPadding.inner_product]
  rfl

theorem position_eq {p e : ℕ} (i j : Fin (2^e)) (a b : Fin (2^p)) :
    position p i a = position p j b ↔ a = b ∧ i = j := by
  simp [position, (pairBasis p e).injective.eq_iff,-pairBasis_apply]

theorem gate_count (p e : ℕ) (g : Steps (p+e)) : (word p e g).gates.length = g.length := by
  have cast {a b : ℕ} (h : a=b) (g : List (Step gates a)) :
      (h ▸ g : List (Step gates b)).length = g.length := by subst b; rfl
  exact cast (pow_add 2 p e) g

end
end OwfCommit.ProverInitializationWord
