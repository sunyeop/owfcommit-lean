import OwfCommit.Arguments.Implementation.Code
import OwfCommit.Arguments.Initialization.Word
import OwfCommit.Recording.PhaseProbes.LoadBits

/-! Copy each final basis bit into a fresh environment wire. The observed slices select the corresponding rows of the read unitary. -/
namespace OwfCommit.ArgumentImplementationOutput

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet ProverInstruments
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open ArgumentImplementationCode (Block Last)
open CHVBranchTransport (embed)
open ProverInitializationWord (position)
open SenderMachine (initialized initialized_target)
open GateOpening (Read)
open MeasuredGateError (kraus)
open ProverResponseLaw (insert)
open NativeSenderOpening (readEffect)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

open CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open PhaseProbeLoad (Address load load_entry)
open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

variable {p : ℕ}

def copy (p : ℕ) := load (n := p) (d := p) (fun i => .inr i)

@[reducible] def output (w : Steps p) : Block p := ⟨p,padWord p w ++ copy p⟩

def diagonal (p : ℕ) : Fin (2^p) ↪ Fin (2^(p+p)) where
  toFun i := pairBasis p p (i,i)
  inj' _ _ h := congrArg Prod.fst ((pairBasis p p).injective h)

theorem copy_eq (p : ℕ) :
    run (copy p) * insert (position p (e := p) 0) = insert (diagonal p) := by
  ext i j : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change run (copy p) i (pairBasis p p (j,0)) = if i = pairBasis p p (j,j) then 1 else 0
  rw [pairBasis_apply,CoherentSimulationPad.unzero,pairBasis_apply]
  exact load_entry (n := p) (d := p) (fun i => .inr i) ((basis p).symm j) i

theorem padded (w : Steps p) :
    run (padWord p w) * insert (position p (e := p) 0) =
      insert (position p (e := p) 0) * run w := by
  ext i j : 1
  obtain ⟨⟨a,b⟩,rfl⟩ := (pairBasis p p).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change run (padWord p w) (pairBasis p p (a,b)) (pairBasis p p (j,0)) = _
  rw [run_pad_entry]
  by_cases h : b = 0
  · subst b
    rw [ite_eq_left rfl]
    exact (OwfCommit.NativeResponseSectors.insert_mul_entry (run w) (position p (e := p) 0) a j).symm
  · rw [ite_eq_right h]
    symm
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨s,e⟩
    exact h (congrArg Prod.snd ((pairBasis p p).injective e.symm))

theorem copied (w : Steps p) :
    run (output w).steps * insert (position p (e := p) 0) = insert (diagonal p) * run w := by
  dsimp only [output]
  rw [run_append,Matrix.mul_assoc,padded,← Matrix.mul_assoc,copy_eq]

theorem slice (w : Steps p) (i a b : Fin (2^p)) :
    kraus (2^p) (2^p) (output w).word.columns i a b = if a = i then run w i b else 0 := by
  refine (ProverInitializationWord.columns p p (output w).steps i a b).trans ?_
  change (run (output w).steps * insert (position p (e := p) 0)) (position p i a) b = _
  rw [copied]
  by_cases h : a = i
  · subst a
    rw [ite_eq_left rfl]
    exact OwfCommit.NativeResponseSectors.insert_mul_entry (run w) (diagonal p) i b
  · rw [ite_eq_right h]
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨s,e⟩
    have eq : (s,s) = (a,i) := (pairBasis p p).injective e
    exact h ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq))

end
end OwfCommit.ArgumentImplementationOutput
