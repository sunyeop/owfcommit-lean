import V19BranchProofLaw
import V19BranchProofSpace
import V19BranchProofStep

/-! A single classical generator for the recursive campaign, including
the zero-round selector. It returns the same option encoding expected
by the suffix controller. -/
namespace OwfCommit.V19BranchProofUniform

open ClassicalInteraction
open V19StackProofCode (Word)
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (constant bind)
open V19ResponderProofLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open V19TailProofCode (Point point cell payload)
open V19ResponderProofOption (encode byCode)
open V19CampaignProofNode (Row History tick next extend)
open V19CampaignProofBranch (Body run)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly const)
open V19RoutineProofSub (minus)
open V19RoutineProofMul (times)
open V19RoutineProofPredicate (natEq)
open V19RoutineProofSlice (take drop joinWords)
open V19RoutineProofScan (wrap project)
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofRelease (literal)
open V19CircuitProofPacket (cat)
open V19ResponderProofData (Access Slots Serves)
open V19ResponderProofCompose (transform)
open V19EmitProofCodec (output)

open V19BranchProofState
open V19BranchProofData (Rows)
open V19BranchProofCodec (seed finish_code)
open V19ResponderProofLoop (Iterate)

variable {X : Type} {r D k t m w pos : X → ℕ} {u : X → Word}
    {B : ∀ x, Body Point (D x) (k x)}
    {s : ∀ x, Fin (m x+1)} {y : ∀ x, Bits (w x + m x)} {q : X → Point}

theorem pull (A : Rows r u B t m w pos) {Y : Type} {l : Y → ℕ} {v : Y → Word} {a : Y → X}
    (G : Access r u l v a) :
    Rows l v (fun i => B (a i)) (fun i => t (a i)) (fun i => m (a i))
      (fun i => w (a i)) (fun i => pos (a i)) where
  code p j c z b y₀ H := A.code (fun i => a (p i)) j c z b y₀ (G.trans H)
  growth := by
    obtain ⟨cap,C,H⟩ := A.growth
    exact ⟨fun i => cap (a i),C.compose (a := a) G.scale,fun i => H (a i)⟩

theorem iterate (A : Rows r u B t m w pos)
    (input : Fits r u) (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (M : Computes r u (digits m)) (W : Computes r u (digits w))
    (P : Computes r u (digits pos)) (S : Computes r u (digits fun x => (s x).val))
    (Y : Computes r u (fun x => List.ofFn (y x))) (Q : Computes r u (fun x => point (q x))) :
    Iterate r u (fun x => initial [] (y x) (q x)) m t
      (fun x => step (B x) (m x) (w x) (pos x) (s x).val) (fun _ => encode record) where
  count := M
  width := K
  period := T
  seed := seed input Y Q
  space := by
    obtain ⟨z,Z,b⟩ := V19BranchProofSpace.bound A input M W (fun x => (s x).val)
      (fun x => initial [] (y x) (q x)) (seed input Y Q)
    exact ⟨z,Z,fun x i h hi _ => b x i h hi⟩
  step a i o H hi I O := V19BranchProofStep.one A M W P S a i o H hi I O

theorem serves (A : Rows r u B t m w pos)
    (input : Fits r u) (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (M : Computes r u (digits m)) (W : Computes r u (digits w))
    (P : Computes r u (digits pos)) (S : Computes r u (digits fun x => (s x).val))
    (Y : Computes r u (fun x => List.ofFn (y x))) (Q : Computes r u (fun x => point (q x))) :
    Serves r u (fun x => run (B x) (t x) (m x) (w x) (pos x) (s x) (y x) (q x))
      (fun x => m x * t x) (fun _ => encode payload) := by
  have L := V19ResponderProofLoop.serves
    (iterate (s := s) (y := y) (q := q) A input K T M W P S Y Q)
  constructor
  · intro Z l v a h H F lt
    apply (L.command a h H F lt).output
    intro i
    exact congrArg (fun v => V19RoutineProofSequence.serial V19GateStream.encodeStep
      (V19DecodeProofLoad.gatesOf v))
      (V19BranchProofLaw.command (B (a i)) _ _ _ (pos (a i)) (s (a i)) [] (y (a i)) (q (a i))
        (h i) (lt i))
  · intro Z l v a h H F eq
    apply (finish_code H.fit (L.output a h H F eq)).output
    intro i
    exact V19BranchProofLaw.output _ _ _ _ _ _ _ _ _ (eq i)

end
end OwfCommit.V19BranchProofUniform
