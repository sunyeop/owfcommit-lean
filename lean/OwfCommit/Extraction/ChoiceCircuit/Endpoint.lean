import OwfCommit.Extraction.ChoiceCircuit.Uniform
import OwfCommit.Extraction.ChoiceCircuit.Plan

/-! Uniform classical generation and readout of the measured choice. Both rejecting conditions keep the same four-tick duration. -/
namespace OwfCommit.ChoiceCircuitEndpoint

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmPair (pair pack)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmSum (numEq)
open WordAlgorithmLoop WordAlgorithmTable
open GateArithmeticTable (room source extended index)
open WordAlgorithmPredicate (branch natLt)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerOption (encode)
open TargetReductionSchedule (Num)
open NativeIHSource (Choice sampleChoice)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open ChoiceCircuitCodec (cells save)
open ChoiceCircuitPlan (plan choose)
open ResponseSamplerCompose (thenDo transform)
open WordAlgorithmPredicate (iteWord)
open GateArithmeticPacket (cat)

variable {X : Type} {r p k T sites padded a b : X → ℕ} {u : X → Word}

theorem encodeChoice {i j : ∀ x, Fin (T x)} {s : ∀ x, Fin (padded x)}
    {v : ∀ x, Fin (T x) → Fin (padded x)}
    (H : Fits r u) (S : Num r u sites)
    (I : Num r u (fun x => (i x).val)) (J : Num r u (fun x => (j x).val))
    (A : Num r u (fun x => (s x).val)) (V : Data r u (fun _ => ones) (fun x => cells (v x))) :
    Computes r u (fun x => encode save (choose (sites x) (i x) (j x) (s x) (v x))) := by
  have ok := WordAlgorithmPredicate.and H (natLt H I J) (natLt H A S)
  have payload := WordAlgorithmPair.mk H I
    (WordAlgorithmPair.mk H J (WordAlgorithmPair.mk H A V))
  apply (iteWord H ok (cat H (literal H [true]) payload) (literal H [false])).output
  intro x
  dsimp only
  by_cases good : i x < j x ∧ (s x).val < sites x
  · have yes : (i x).val < (j x).val ∧ (s x).val < sites x := good
    rw [ite_eq_left yes,ChoiceCircuitPlan.choose,dite_eq_left good]
    rfl
  · have no : ¬ ((i x).val < (j x).val ∧ (s x).val < sites x) := good
    rw [ite_eq_right no,ChoiceCircuitPlan.choose,dite_eq_right good]
    rfl

theorem serves (H : Fits r u) (P : Num r u p) (K : Num r u k)
    (N : Num r u T) (S : Num r u sites) (M : Num r u padded)
    (stop : ∀ x, 2^a x = T x) (slot : ∀ x, 2^b x = padded x) :
    Serves r u (fun x => plan (p x) (k x) (sites x) (stop x) (slot x))
      (fun _ => 4) (fun _ => encode save) := by
  have A := ChoiceCircuitUniform.position H P K N stop
  have B := ChoiceCircuitUniform.position H P K M slot
  have D := ChoiceCircuitUniform.tape H P K N M slot
  unfold plan
  apply thenDo (m := fun _ => 3) _ A K (number H 1)
  intro Y y v q h G _ _ I
  apply thenDo (m := fun _ => 2) _ (A.pull G) (G.get K) (number G.fit 1)
  intro Z z w t l L _ _ J
  have F := G.trans L
  apply thenDo (m := fun _ => 1) _ (B.pull F) (F.get K) (number F.fit 1)
  intro U g o f m R _ _ C
  have E := F.trans R
  apply transform _ (D.pull E)
  intro V n u e tape O T
  exact encodeChoice O.fit (O.get (E.get S)) (O.get (R.get (L.get I))) (O.get (R.get J))
    (O.get C) T

/-- The two selected positions always use the recorded source. -/
theorem scheduled {c : ∀ x, Choice (T x) (sites x) (padded x)} {i : ∀ x, Fin (T x)}
    (H : Fits r u) (B : Computes r u (fun x => save (c x)))
    (I : Num r u (fun x => (i x).val)) :
    Num r u (fun x => ((c x).schedule (i x)).val) := by
  obtain ⟨F,L,S,_⟩ := ChoiceCircuitCodec.read H B
  have D := ChoiceCircuitCodec.tape (i := i) H B I
  have left := WordAlgorithmPredicate.natEq H I F
  have right := WordAlgorithmPredicate.natEq H I L
  apply (iteWord H right S (iteWord H left S D)).output
  intro x
  dsimp only [digits]
  by_cases last : i x = (c x).slots.2
  · rw [last,Choice.schedule_last,ite_eq_left rfl]
  have ne : (i x).val ≠ (c x).slots.2.val := fun h => last (Fin.ext h)
  rw [ite_eq_right ne]
  by_cases first : i x = (c x).slots.1
  · rw [first,Choice.schedule_first,ite_eq_left rfl]
  have other : (i x).val ≠ (c x).slots.1.val := fun h => first (Fin.ext h)
  rw [ite_eq_right other,Choice.schedule,SourceStopExecution.force,
    Function.update_of_ne last,Function.update_of_ne first]

end
end OwfCommit.ChoiceCircuitEndpoint
