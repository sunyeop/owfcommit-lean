import V19PickProofUniform
import V19PickProofPlan

/-! Uniform classical generation and readout of the measured choice. Both rejecting conditions keep the same four-tick duration. -/
namespace OwfCommit.V19PickProofEndpoint

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofPair (pair pack)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofSum (numEq)
open V19RoutineProofLoop V19RoutineProofTable
open V19CircuitProofTable (room source extended index)
open V19RoutineProofPredicate (branch natLt)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofOption (encode)
open V19TargetProofSchedule (Num)
open NativeIHSource (Choice sampleChoice)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open V19PickProofCodec (cells save)
open V19PickProofPlan (plan choose)
open V19ResponderProofCompose (thenDo transform)
open V19RoutineProofPredicate (iteWord)
open V19CircuitProofPacket (cat)

variable {X : Type} {r p k T sites padded a b : X → ℕ} {u : X → Word}

theorem encodeChoice {i j : ∀ x, Fin (T x)} {s : ∀ x, Fin (padded x)}
    {v : ∀ x, Fin (T x) → Fin (padded x)}
    (H : Fits r u) (S : Num r u sites)
    (I : Num r u (fun x => (i x).val)) (J : Num r u (fun x => (j x).val))
    (A : Num r u (fun x => (s x).val)) (V : Data r u (fun _ => ones) (fun x => cells (v x))) :
    Computes r u (fun x => encode save (choose (sites x) (i x) (j x) (s x) (v x))) := by
  have ok := V19RoutineProofPredicate.and H (natLt H I J) (natLt H A S)
  have payload := V19RoutineProofPair.mk H I
    (V19RoutineProofPair.mk H J (V19RoutineProofPair.mk H A V))
  apply (iteWord H ok (cat H (literal H [true]) payload) (literal H [false])).output
  intro x
  dsimp only
  by_cases good : i x < j x ∧ (s x).val < sites x
  · have yes : (i x).val < (j x).val ∧ (s x).val < sites x := good
    rw [ite_eq_left yes,V19PickProofPlan.choose,dite_eq_left good]
    rfl
  · have no : ¬ ((i x).val < (j x).val ∧ (s x).val < sites x) := good
    rw [ite_eq_right no,V19PickProofPlan.choose,dite_eq_right good]
    rfl

theorem serves (H : Fits r u) (P : Num r u p) (K : Num r u k)
    (N : Num r u T) (S : Num r u sites) (M : Num r u padded)
    (stop : ∀ x, 2^a x = T x) (slot : ∀ x, 2^b x = padded x) :
    Serves r u (fun x => plan (p x) (k x) (sites x) (stop x) (slot x))
      (fun _ => 4) (fun _ => encode save) := by
  have A := V19PickProofUniform.position H P K N stop
  have B := V19PickProofUniform.position H P K M slot
  have D := V19PickProofUniform.tape H P K N M slot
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
  obtain ⟨F,L,S,_⟩ := V19PickProofCodec.read H B
  have D := V19PickProofCodec.tape (i := i) H B I
  have left := V19RoutineProofPredicate.natEq H I F
  have right := V19RoutineProofPredicate.natEq H I L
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
end OwfCommit.V19PickProofEndpoint
