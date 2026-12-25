import V19FiniteProofGuard

/-! All polynomial-size calls select their actual short context after a single fixed cutoff. -/
namespace OwfCommit.V19FiniteProofShort

open ClassicalInteraction V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofHistory (History)
open V19RoutineProofPredicate (Checks transfer)
open V19HonestProofBits (len)
open V19StackProofCode (Word)
open V19UniformSender (Program observer interpreter)
open V19HeavyPrefixWorkspace (tree)
open V19CommonPhysicalRoot (masks)
open V19FiniteProofPadding (source mask sourceCost maskCost)
open V19FiniteProofBounds (quota tree_small mask_small)
open V19FiniteProofFibres (source_iff mask_iff bytes)
open V19FiniteProofTest (gate)
open scoped Classical
open V19RoutineProofTrace (record)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (P : BitProtocol) (A : Program) (S : TwoPhaseCommitment.Schedule) (n : ℕ)
    (R : PublicStop.Rule) (j : ℕ) {t : Transcript} {m c : Message}

theorem source_mem (h : (record t).length + c.length ≤ 2^n) :
    (t,c) ∈ source n (tree (interpreter.circuit P A n) S n R j) :=
  (source_iff _ _ _ _).mpr (h.trans (le_max_left _ _))

theorem mask_mem (h : (record t).length + m.length + c.length ≤ 2^n) :
    (t,m,c) ∈ mask n (masks (interpreter.circuit P A n) S n R j) :=
  (mask_iff _ _ _ _ _).mpr (h.trans (le_max_left _ _))

theorem later {X : Type} {n Z : X → ℕ} (poly : Poly n Z) :
    ∃ N, ∀ x, N ≤ n x → Z x ≤ 2^(n x) := by
  obtain ⟨c,k,b⟩ := poly
  obtain ⟨N,h⟩ := Filter.eventually_atTop.1 (V19FiniteProofTest.eventually_large
    (f := fun i => c*(i+1)^k) ⟨c,k,fun _ => le_rfl⟩)
  exact ⟨N,fun x hx => (b x).trans (h (n x) hx)⟩

end

end OwfCommit.V19FiniteProofShort
