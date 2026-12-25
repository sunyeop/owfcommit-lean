import V19BranchProofBudget
import V19BranchProofWindow
import V19JobProofEndpoint

/-! A public slot budget and row clock for each normal input.
The budget works simultaneously for all choices of copy and site. -/
namespace OwfCommit.V19BranchProofSchedule

open ClassicalInteraction
open V19FlowProofPlan (Plan Bounded)
open V19CampaignProofBranch (Body)
open V19CampaignProofNode (Row History)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly const)
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program width memory observer)
open V19TailProofCode (Point point payload)
open V19BranchProofData (Rows Reached)
open V19EmitProofCoin (Coin)
open V19EmitProofNative (Inputs Accuracy)
open V19PivotProofView (Fields)
open V19EmitProofPlan (plan bill)
open V19TailProofCoins (draw)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open V19BranchProofNative (Enough ticks query)
open V19BranchProofWindow (Generates)
open V19SourceExtraction (pivots labelWidth)
open V19EmitProofRows (coin)
open V19PropagateProof (precision precision_pos)
open V19ProtectedMiss (sitesAt)
open V19JobProofSource (selected)
open V19MarkedDecomposition (componentCopies)
open V19TargetProofSchedule (Num)
open V19RoutineProofMul (power)

variable (cfg : V19CHVDiscreteCut.Parameters) (t : ℕ)
    {X : Type} {r n k z : X → ℕ} {u : X → Word}
    (h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)

local notation "sched" => V19Grid.schedule I.wire f
local notation "M" => (fun x => pivots (n x) (d (n x)))
local notation "L" => (fun x => V19Parameters.output (n x) 0)
local notation "Z₀" => (fun x => coin cfg (h x))
local notation "R₀" => (fun x => precision (M x) (n x) t)

include W in
theorem dimensions (input : Fits r u) (N : Num r u n) : Num r u M ∧ Num r u L :=
  ⟨V19TagProof.pivots_code input N (V19RoutineProofWidth.invoke W input N),
    V19HonestProofCompute.out input N (number input 0)⟩

include W in
theorem accuracy (input : Fits r u) (N : Num r u n) :
    Accuracy r u Z₀ R₀ := by
  obtain ⟨m,w⟩ := dimensions W input N
  have one := number input 1
  refine ⟨number input _,times input (number input _) (plus input w m),?_,
    fun _ => precision_pos _ _ _⟩
  exact times input (times input (number input 8) (plus input m one))
    (power input (plus input N one) t)

theorem reserve (input : Fits r u) (N : Num r u n) (Z : Poly r z) :
    ∃ a l : ℕ, ∀ x (i : Fin ((sched).copies.count (n x))) (site : Fin (sitesAt I f (n x))) slot,
      a * (r x + 1)^l ≤ slot →
        Enough hf C W P A (n x) slot (selected I f (n x) i site)
          (Z₀ x) (R₀ x) (M x) (L x) (z x) := by
  have G := V19HonestProofPrograms.build f C W input N
  obtain ⟨m,w⟩ := dimensions W input N
  have O := times input G.count G.span
  have offset := plus input O (times input (V19JobProofEndpoint.sites C W f input N)
    (times input (number input 2) m))
  have R := accuracy W cfg t h input N
  obtain ⟨a,l,H⟩ := V19BranchProofBudget.reserve (coin := Z₀) hf C W P A
    (size input N) (size input m) (size input w) Z (size input offset)
    (size input R.total) (size input R.inverse) R.positive
  refine ⟨a,l,?_⟩
  intro x i site slot large
  exact H x _ slot (Nat.add_le_add (Nat.mul_le_mul_right _ i.isLt.le)
    (Nat.mul_le_mul_right _ site.isLt.le)) large

variable (cut : ∀ x, Fin (pivots (n x) (d (n x)) + 1))

include W in
theorem clock (input : Fits r u) (N : Num r u n)
    (Cut : Num r u (fun x => (cut x).val)) :
    Num r u (fun x => ticks (M x) (cut x).val) :=
  V19BranchProofWindow.clock (m := M) cut input (dimensions W input N).1 Cut

variable {c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((V19Grid.schedule I.wire f).repetitionsPred (n x)+1)}
    {site : ∀ x, Fin (sitesAt I f (n x))}
    {q : X → Point} {y : ∀ x, Bits (labelWidth (n x) (d (n x)))}

local notation "offset" => (fun i => selected I f (n i)
  (componentCopies sched (n i) (c i) (j i)) (site i))

theorem serves (emit : Generates hf C W P A)
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (Site : Num r u (fun x => (site x).val)) (Cut : Num r u (fun x => (cut x).val))
    (Q : Computes r u (fun x => point (q x))) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Serves r u (fun i => query hf C W P A (n i) (k i) (offset i) (Z₀ i) (R₀ i)
      (M i) (L i) (cut i) (q i) (y i)) (fun i => ticks (M i) (cut i).val)
      (fun _ => encode payload) := by
  have J := V19TargetProofSelect.component f C W (c := c) (j := j) input N D B
  have O := V19JobProofEndpoint.offset C W (i := fun x => componentCopies sched (n x) (c x) (j x))
    (site := site) input N J Site
  obtain ⟨m,w⟩ := dimensions W input N
  exact V19BranchProofWindow.serves hf C W P A emit (m := M) (w := L) (off := offset) cut (q := q) (y := y)
    input N K O m w Cut (accuracy W cfg t h input N) Q Y

theorem padded (emit : Generates hf C W P A) {left right : X → ℕ}
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (Site : Num r u (fun x => (site x).val)) (Cut : Num r u (fun x => (cut x).val))
    (Q : Computes r u (fun x => point (q x))) (Y : Computes r u (fun x => List.ofFn (y x)))
    (J : Num r u left) (G : Num r u right) :
    Serves r u (fun i => V19FlowProofExtend.extend (left i) (right i)
      (query hf C W P A (n i) (k i) (offset i) (Z₀ i) (R₀ i)
        (M i) (L i) (cut i) (q i) (y i))) (fun i => ticks (M i) (cut i).val)
      (fun _ => encode payload) :=
  V19FlowProofExtend.serves (V19SendProofUniform.sizes A input N).1 J G
    (serves hf C W P A cfg t h cut (c := c) (j := j) (site := site) (q := q) (y := y)
      emit input N K D B Site Cut Q Y)

end
end OwfCommit.V19BranchProofSchedule
