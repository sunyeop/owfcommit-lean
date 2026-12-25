import V19BranchProofAttach

/-! Generate a complete query, from the padded selector through the
last ordinary suffix row. At a zero cut the branch is the empty
public prefix. At the final cut the suffix is the empty tape. -/
namespace OwfCommit.V19BranchProofQuery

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

open V19BranchProofData (Rows)
open V19BranchProofAttach (suffix)
open V19CampaignProofSelection (padded)
open V19ResponderProofCompose (thenDo)
open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy
local notation "castTarget" => OwfCommit.V19CHVIdealStrategy.targetFor

section
variable {m w D k : ℕ}

def ask (cut : Fin (m+1)) (coin : Plan (Bits (Nat.clog 2 (cut.val+1))) D k)
    (B : Body Point D k) (t : ℕ)
    (last : Point → Plan (Option (History Point (m-cut.val) w)) D k)
    (q : Point) (y : Bits (w+m)) : Plan (Option (History Point m w)) D k :=
  bind (padded coin (fun i => run B t cut.val (w+(m-cut.val)) 0 i (castTarget cut y) q))
    (1+cut.val*t) (suffix cut last)

theorem reindex {a b : ℕ} (e : a = b) (y : Bits b) :
    List.ofFn y = List.ofFn (fun i => y (Fin.cast e i)) := by
  cases e
  rfl

theorem cast (cut : Fin (m+1)) (y : Bits (w+m)) :
    List.ofFn y = List.ofFn (castTarget cut y) :=
  reindex (by have := cut.isLt; omega) y

end

variable {X : Type} {r D k t m w l : X → ℕ} {u : X → Word}
    (cut : ∀ i, Fin (m i+1))
    {coin : ∀ i, Plan (Bits (Nat.clog 2 ((cut i).val+1))) (D i) (k i)}
    {B : ∀ i, Body Point (D i) (k i)}
    {last : ∀ i, Point → Plan (Option (History Point (m i-(cut i).val) (w i))) (D i) (k i)}
    {q : X → Point} {y : ∀ i, Bits (w i + m i)}

local notation "rounds" => (fun i => (cut i).val)
local notation "rowWidth" => (fun i => w i + (m i-(cut i).val))

theorem serves (input : Fits r u) (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (M : Computes r u (digits m)) (W : Computes r u (digits w))
    (C : Computes r u (digits rounds)) (Q : Computes r u (fun i => point (q i)))
    (Y : Computes r u (fun i => List.ofFn (y i)))
    (fair : Serves r u coin (fun _ => 1) (fun _ b => List.ofFn b))
    (A : Rows r u B t rounds rowWidth (fun _ => 0))
    (L : ∀ {Z : Type} {s : Z → ℕ} {v : Z → Word} (a : Z → X) (z : Z → Point),
      Access r u s v a → Computes s v (fun j => point (z j)) →
      Serves s v (fun j => last (a j) (z j)) (fun j => l (a j)) (fun _ => encode payload)) :
    Serves r u (fun i => ask (cut i) (coin i) (B i) (t i) (last i) (q i) (y i))
      (fun i => 1+(cut i).val*t i+l i) (fun _ => encode payload) := by
  let target := fun i => castTarget (cut i) (y i)
  let table := fun i s => run (B i) (t i) (cut i).val (rowWidth i) 0 s (target i) (q i)
  have one := number input 1
  have width := plus input W (minus input M C)
  have targetCode : Computes r u (fun i => List.ofFn (target i)) := Y.output (fun i => cast _ _)
  have first : Serves r u (fun i => padded (coin i) (table i))
      (fun i => 1+(cut i).val*t i) (fun _ => encode payload) := by
    apply V19BranchProofSelection.serves (m := fun i => (cut i).val+1) (U := table)
      (t := fun i => (cut i).val*t i) (code := fun _ => payload) input K (plus input C one) fair
    intro Z s v a i H I
    exact V19BranchProofUniform.serves (s := i) (y := fun j => target (a j))
      (q := fun j => q (a j)) (V19BranchProofUniform.pull A H) H.fit
      (H.get K) (H.get T) (H.get C) (H.get width) (number H.fit 0) I (H.get targetCode) (H.get Q)
  apply thenDo (m := l) (fun i => suffix (cut i) (last i)) first K
    (plus input one (times input C T))
  intro Z s v a h H _ _ F
  apply V19BranchProofAttach.serves (w := fun j => w (a j)) (fun j => cut (a j))
    (last := fun j => last (a j)) (p := fun j => (padded (coin (a j)) (table (a j))).output (h j))
    H.fit F
  intro Y₀ g u₀ b z G Z₀
  exact L (fun j => a (b j)) z (H.trans G) Z₀

end
end OwfCommit.V19BranchProofQuery
