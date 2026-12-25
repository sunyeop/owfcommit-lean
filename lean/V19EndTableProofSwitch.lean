import V19EndTableProofUniform

/-! Rebase a closing script on another classical input. A rejected input
produces an empty command list and a correctly sized absent report. -/
namespace OwfCommit.V19EndTableProofSwitch
open V19EndProofScript V19FlowProofPlan
open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19RoutineProofRelease V19RoutineProofBit
open V19ResponderProofData (Access Slots Serves)
open V19ResponderProofLocal (constant)
open V19RoutineProofPredicate (Checks)
open V19FlowProofSpec (record)
open V19CircuitProofPacket (cat)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p v : X → ℕ} {u : X → Word} {S : ∀ x, Script (p x) (v x)}

theorem rebase {Y : Type} {s : Y → ℕ} {z : Y → Word} {k : Y → ℕ} (f : Y → X)
    (input : Fits r u) (R : Computes r u (digits r)) (B : Built r u S)
    (fit : Fits s z) (bound : Poly s (fun y => r (f y))) (read : Computes s z (fun i => u (f i)))
    (K : Computes s z (digits k)) :
    Serves s z (fun i => run (S (f i)) (k i)) (fun _ => 6) (fun _ => record) := by
  have A : Access r u s z f := ⟨fit,bound,read⟩
  exact {
    command := fun _ h G H _ =>
      V19EndTableProof.commands input B (A.trans G) (h := h) ⟨G.get K,H.count,H.data⟩
    output := fun _ h G H _ =>
      V19EndTableProof.report R B (A.trans G) (h := h) ⟨G.get K,H.count,H.data⟩ }

theorem branch {k : X → ℕ} {A : X → Prop} [DecidablePred A]
    {P : ∀ x, Plan (Option (Bits (v x))) (2^(p x)) (k x)}
    (checks : Checks r u A) (payload : Computes r u (digits v))
    (serve : Serves (fun i : Subtype A => r i.val) (fun i => u i.val)
      (fun i => P i.val) (fun _ => 6) (fun _ => record))
    (miss : ∀ x, ¬ A x → P x = constant none) :
    Serves r u P (fun _ => 6) (fun _ => record) := by
  constructor
  · intro Y s z f h G H limit
    apply V19RoutineProofPredicate.branch (P := fun y => A (f y)) G.fit (G.get checks)
    · let p := fun i : {y // A (f y)} => i.val
      let j := fun i : {y // A (f y)} => (⟨f i.val,i.property⟩ : Subtype A)
      have L := G.restrict p
      exact serve.command j (fun i => h i.val) ⟨L.fit,L.scale,L.read⟩ (H.restrict p)
        (fun i => limit i.val)
    · let p := fun i : {y // ¬ A (f y)} => i.val
      apply (literal (G.fit.restrict p) [false]).output
      intro i
      dsimp only
      rw [miss _ i.property]
      rfl
  · intro Y s z f h G H limit
    apply V19RoutineProofPredicate.branch (P := fun y => A (f y)) G.fit (G.get checks)
    · let p := fun i : {y // A (f y)} => i.val
      let j := fun i : {y // A (f y)} => (⟨f i.val,i.property⟩ : Subtype A)
      have L := G.restrict p
      exact serve.output j (fun i => h i.val) ⟨L.fit,L.scale,L.read⟩ (H.restrict p)
        (fun i => limit i.val)
    · let p := fun i : {y // ¬ A (f y)} => i.val
      have empty := cat G.fit (literal G.fit [false]) (uniformBits G.fit (G.get payload) false)
      apply (empty.restrict p).output
      intro i
      simp only [p,miss _ i.property,constant,record,Option.isSome_none,Option.getD_none,
        List.ofFn_const,List.cons_append,List.nil_append]

end
end OwfCommit.V19EndTableProofSwitch
