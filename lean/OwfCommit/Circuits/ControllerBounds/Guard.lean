import OwfCommit.Circuits.ControllerBounds.Test
import OwfCommit.Circuits.ControllerBounds.Bounds
import OwfCommit.Circuits.ControllerBounds.Fibres

/-! Polynomial-time membership tests for both enlarged domains. Only the public clock and the encoded fields are read. -/
namespace OwfCommit.ControllerBoundGuard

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n j : X → ℕ} {u m c : X → Word} {t : X → Transcript}
  {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

set_option maxRecDepth 2400
set_option maxHeartbeats 1300000
attribute [local irreducible] ProtocolGrid.schedule

theorem budget (A : Program) {B : ℕ → ℕ} (H : Poly n j) (D : Poly id B) :
    Poly n (fun x => quota A (n x) (j x) (B (n x))) := by
  have p : Poly n (fun x => B (n x)) := D.restrict n
  exact ((H.mul (((const n 4).mul p).add (const n 3))).add (const n 1)).add
    ((const n 2).mul ((self n).fuel (observer A)))

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
include hf C W

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f

theorem source_test (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits j)) (H : Poly n j)
    (T : History r u t) (U : Computes r u c) :
    Checks r u (fun x => (t x,c x) ∈ source (n x)
      (tree (interpreter.circuit P A (n x)) S₀ (n x) R₀ (j x))) := by
  obtain ⟨B,D,legal⟩ := HonestImplementationTraffic.limits hf C W
  let L := fun a b => (tree (interpreter.circuit P A a) S₀ a R₀ b).sup sourceCost
  have bound : Poly n (fun x => L (n x) (j x)) := by
    apply (budget A H D).mono
    intro x
    apply Finset.sup_le
    rintro ⟨s,v⟩ h
    change @sourceCost Message (s,v) ≤ quota A (n x) (j x) (B (n x))
    rw [sourceCost,bytes,ControllerBoundPadding.message]
    exact
      tree_small P A S₀ (n x) R₀ (j x) (legal _) h
  apply transfer (gate input N J (plus input (len input T) (len input U)) L H bound)
  intro x
  exact (source_iff _ _ _ _).symm

theorem mask_test (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits j)) (H : Poly n j)
    (T : History r u t) (M : Computes r u m) (U : Computes r u c) :
    Checks r u (fun x => (t x,m x,c x) ∈ mask (n x)
      (masks (interpreter.circuit P A (n x)) S₀ (n x) R₀ (j x))) := by
  obtain ⟨B,D,legal⟩ := HonestImplementationTraffic.limits hf C W
  let L := fun a b => (masks (interpreter.circuit P A a) S₀ a R₀ b).sup maskCost
  have bound : Poly n (fun x => L (n x) (j x)) := by
    apply (budget A H D).mono
    intro x
    apply Finset.sup_le
    rintro ⟨s,w,v⟩ h
    change @maskCost Message (s,w,v) ≤ quota A (n x) (j x) (B (n x))
    rw [maskCost,bytes,ControllerBoundPadding.message]
    exact
      mask_small P A S₀ (n x) R₀ (j x) (legal _) h
  apply transfer (gate input N J (plus input (plus input (len input T) (len input M)) (len input U)) L H bound)
  intro x
  exact (mask_iff _ _ _ _ _).symm

end

end OwfCommit.ControllerBoundGuard
