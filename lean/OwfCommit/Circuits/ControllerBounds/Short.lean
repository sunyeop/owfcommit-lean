import OwfCommit.Circuits.ControllerBounds.Guard

/-! All polynomial-size calls select their actual short context after a single fixed cutoff. -/
namespace OwfCommit.ControllerBoundShort

open ClassicalInteraction PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmHistory (History)
open WordAlgorithmPredicate (Checks transfer)
open HonestImplementationBits (len)
open StackProgramCode (Word)
open SenderMachine (Program observer interpreter)
open HeavyPrefixWorkspace (tree)
open CommonPhysicalRoot (masks)
open ControllerBoundPadding (source mask sourceCost maskCost)
open ControllerBoundBounds (quota tree_small mask_small)
open ControllerBoundFibres (source_iff mask_iff bytes)
open ControllerBoundTest (gate)
open scoped Classical
open WordAlgorithmTrace (record)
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
  obtain ⟨N,h⟩ := Filter.eventually_atTop.1 (ControllerBoundTest.eventually_large
    (f := fun i => c*(i+1)^k) ⟨c,k,fun _ => le_rfl⟩)
  exact ⟨N,fun x hx => (b x).trans (h (n x) hx)⟩

end

end OwfCommit.ControllerBoundShort
