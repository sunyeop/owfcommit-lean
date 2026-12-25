import V19BranchProofCodec

/-! Generate one transition on an arbitrary readable loop register.
A failed register never calls the row plan again. -/
namespace OwfCommit.V19BranchProofStep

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
open V19BranchProofData (Rows reached)
open V19BranchProofCodec (parse update_code)

variable {X : Type} {r D k t m w pos : X → ℕ} {u : X → Word}
    {B : ∀ x, Body Point (D x) (k x)} {selector : X → ℕ}

theorem one (A : Rows r u B t m w pos)
    (M : Computes r u (digits m)) (W : Computes r u (digits w))
    (P : Computes r u (digits pos)) (S : Computes r u (digits selector))
    {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (i : Y → ℕ) (o : Y → State)
    (H : Access r u s v a) (hi : ∀ y, i y < m (a y))
    (J : Computes s v (digits i)) (O : Computes s v (fun y => encode record (o y))) :
    Serves s v (fun y => step (B (a y)) (m (a y)) (w (a y)) (pos (a y)) (selector (a y)) (i y) (o y))
      (fun y => t (a y)) (fun _ => encode record) := by
  let j := fun y => pos (a y)+i y
  let c := fun y => w (a y)+(m (a y)-(i y+1))
  let flag := fun y => decide (selector (a y)-i y=1)
  have L : Computes s v (digits j) := plus H.fit (H.get P) J
  have Z : Computes s v (digits c) :=
    plus H.fit (H.get W) (minus H.fit (H.get M) (plus H.fit J (number H.fit 1)))
  have F : Computes s v (fun y => [flag y]) :=
    natEq H.fit (minus H.fit (H.get S) J) (number H.fit 1)
  apply V19ResponderProofOption.serves (o := o) (e := fun _ => record) H.fit O
  · intro Z₀ l d f z G eq R
    obtain ⟨U,V,Q⟩ := parse (z := z) G.fit R
    have N := G.get Z
    have Y₀ := V19BranchProofCodec.read G.fit (plus G.fit N (number G.fit 1)) V
    have row := A.code (fun x => a (f x)) (fun x => j (f x)) (fun x => c (f x))
      (fun x => (z x).2.2) (fun x => flag (f x))
      (fun x => target (c (f x)+1) (z x).2.1) (H.trans G) (fun x => reached (hi (f x)))
      (G.get L) N Q (G.get F) Y₀
    simp only [eq]
    apply transform (fun x => save (c := c (f x)) (z x).1) row
    intro I g p e answer K E
    exact update_code (o := answer) K.fit (K.get U) E
  · intro Z₀ l d f G eq
    simp only [eq,step,act]
    exact V19ResponderProofOption.failed G.fit

end
end OwfCommit.V19BranchProofStep
