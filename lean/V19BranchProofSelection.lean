import V19CampaignProofSelection
import V19ResponderProofSelect
import V19ResponderProofOption

/-! The measured binary selector is decoded exactly. A code outside
the requested range is served by the idle failed plan, including for
a zero-bit selector. -/
namespace OwfCommit.V19BranchProofSelection

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary (ones)
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (constant bind map)
open V19ResponderProofData (Access Serves)
open V19ResponderProofCompose (transform thenDo)
open V19ResponderProofOption (encode failed servesFlag)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofPredicate (natLt)
open V19RoutineProofSum (numEq)
open V19PendingSelection (decodePosition)
open V19CampaignProofSelection (padded)
open PermutationDecoder (binary)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem present (m : ℕ) (x : Fin (2^(Nat.clog 2 m))) :
    decide (x.val < m) = (decodePosition m x).isSome := by
  unfold decodePosition
  split <;> simp_all

theorem recovered {m : ℕ} {x : Fin (2^(Nat.clog 2 m))} {i : Fin m}
    (e : decodePosition m x = some i) : x.val = i.val := by
  unfold decodePosition at e
  split at e
  · exact congrArg Fin.val (Option.some.inj e)
  · contradiction

variable {X : Type} {r D k t m : X → ℕ} {u : X → Word} {α : X → Type}
    {coin : ∀ x, Plan (Bits (Nat.clog 2 (m x))) (D x) (k x)}
    {U : ∀ x, Fin (m x) → Plan (Option (α x)) (D x) (k x)}
    {code : ∀ x, α x → Word}

theorem serves (input : Fits r u) (K : Computes r u (digits k)) (M : Computes r u (digits m))
    (fair : Serves r u coin (fun _ => 1) (fun _ b => List.ofFn b))
    (body : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (i : ∀ y, Fin (m (a y))),
      Access r u s v a → Computes s v (digits fun y => (i y).val) →
      Serves s v (fun y => U (a y) (i y)) (fun y => t (a y)) (fun y => encode (code (a y)))) :
    Serves r u (fun x => padded (coin x) (U x)) (fun x => 1+t x) (fun x => encode (code x)) := by
  have R : Serves r u (fun x => map (coin x) (binary _)) (fun _ => 1)
      (fun _ i => ones i.val) := by
    apply transform (fun x => binary (Nat.clog 2 (m x))) fair
    intro Y s v a bits H E
    exact V19ResponderProofSelect.rank (t := bits) H.fit (H.get M) E
  unfold padded
  apply thenDo (m := t) (fun x i => (decodePosition (m x) i).elim (constant none) (U x)) R K
    (number input 1)
  intro Y s v a h H _ _ J
  let j := fun y => (map (coin (a y)) (binary _)).output (h y)
  let sel := fun y => decodePosition (m (a y)) (j y)
  have S : Computes s v (fun y => [(sel y).isSome]) :=
    (natLt H.fit J (H.get M)).output (fun y => congrArg (fun b => [b]) (present _ _))
  apply servesFlag (o := sel) S
  · intro Z l w b i G eq
    have I := numEq (G.get J) (fun x => recovered (eq x))
    change ∀ x, decodePosition (m (a (b x))) (j (b x)) = some (i x) at eq
    change Serves l w (fun x => (decodePosition (m (a (b x))) (j (b x))).elim
      (constant none) (U (a (b x)))) _ _
    simp only [eq,Option.elim_some]
    exact body _ i (H.trans G) I
  · intro Z l w b G eq
    change ∀ x, decodePosition (m (a (b x))) (j (b x)) = none at eq
    change Serves l w (fun x => (decodePosition (m (a (b x))) (j (b x))).elim
      (constant none) (U (a (b x)))) _ _
    simp only [eq,Option.elim_none]
    exact failed G.fit

end
end OwfCommit.V19BranchProofSelection
