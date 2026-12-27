import OwfCommit.Arguments.Initialization.Word

/-! Extract each measured operator from an expansion on disjoint
environment addresses. Every unoccupied outcome has operator zero. -/
namespace OwfCommit.ProverInitializationSlice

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


open ProverInitializationWord (position position_eq columns)
open private OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

variable {p e : ℕ} {Ω : Type} [Fintype Ω] (g : Steps (p+e))
    (a : Ω ↪ Fin (2^e)) (K : Ω → Operator (2^p))
    (col : run g * insert (position p (e := e) 0) = ∑ x : Ω, insert (position p (a x)) * K x)

omit [Fintype Ω] in
theorem off (x : Ω) (i : Fin (2^e)) (ne : a x ≠ i) (b c : Fin (2^p)) :
    (insert (position p (a x)) * K x) (position p i b) c = 0 := by
  apply OwfCommit.NativeResponseSectors.insert_mul_outside
  rintro ⟨d,eq⟩
  exact ne ((position_eq (a x) i d b).mp eq).2

include col in
theorem yes (x : Ω) :
    kraus (2^p) (2^e) (word p e g).columns (a x) = K x := by
  ext b c : 1
  rw [columns,col,Matrix.sum_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · exact OwfCommit.NativeResponseSectors.insert_mul_entry _ _ _ _
  · intro y _ ne
    exact off a K y (a x) (fun eq => ne (a.injective eq)) b c

include col in
theorem no (i : Fin (2^e)) (ne : i ∉ Set.range a) :
    kraus (2^p) (2^e) (word p e g).columns i = 0 := by
  ext b c : 1
  rw [columns,col,Matrix.sum_apply,Matrix.zero_apply]
  exact Finset.sum_eq_zero fun x _ => off a K x i (fun eq => ne ⟨x,eq⟩) b c

end
end OwfCommit.ProverInitializationSlice
