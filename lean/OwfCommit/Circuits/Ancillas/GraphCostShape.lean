import OwfCommit.Circuits.Ancillas.GraphCostTrace

/-!
# Order of the controller calls on every supported graph execution

A branch starts with one classical observation. Each subsequent request
is an invocation, including when an edge or a round stops early. The
proof follows the original probability kernels without discarding any
supported transcript or replacing the distributions on private states.
-/
namespace OwfCommit.CircuitFreshGraph

open CircuitInteractionCost (Trace Request Packets)
open PrefixExecution HamiltonianProtocol

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2800

namespace Shape

variable {X Y : Type} {μ : PMF X} {ν : X → PMF Y} {a b : ℕ}
  {p q r : List Request → Prop}

def Holds (T : Trace μ a) (p : List Request → Prop) : Prop :=
  ∀ z ∈ T.law.support, p z.2

theorem record (xs : List Request) (le : xs.length ≤ a) (h : p xs) :
    Holds (Trace.record μ xs le) p := by
  intro z hz
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact h

theorem map (T : Trace μ a) (f : X → Y) (h : Holds T p) : Holds (T.map f) p := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact h x hx

theorem bind (T : Trace μ a) (U : ∀ x, Trace (ν x) b)
    (h : Holds T p) (k : ∀ x, Holds (U x) q)
    (concat : ∀ xs ys, p xs → q ys → r (xs ++ ys)) :
    Holds (T.bind U) r := by
  intro z hz
  obtain ⟨x,hx,next⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp next
  exact concat _ _ (h x hx) (k x.1 y hy)

def All (f : Request → Prop) (xs : List Request) := ∀ a ∈ xs, f a

def Start (f : Request → Prop) (s : Request) (xs : List Request) :=
  ∃ ys, xs = s :: ys ∧ All f ys

variable {f : Request → Prop}

theorem empty : All f [] := by simp [All]

theorem append (xs ys : List Request) (a : All f xs) (b : All f ys) :
    All f (xs ++ ys) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (a i) (b i)

theorem skip : Holds (Trace.skip μ a) (All f) := record _ _ empty

theorem once {s : Request} (h : f s) : Holds (Trace.once μ s) (All f) := by
  apply record
  simpa only [All,List.mem_singleton,forall_eq] using h

theorem concat (T : Trace μ a) (U : ∀ x, Trace (ν x) b)
    (h : Holds T (All f)) (k : ∀ x, Holds (U x) (All f)) :
    Holds (T.bind U) (All f) := bind T U h k append

theorem relax (T : Trace μ a) (le : a ≤ b) (h : Holds T p) :
    Holds (T.relax le) p := h

theorem cast {μ' : PMF X} {T : Trace μ' a} {e : Trace μ a = Trace μ' a}
    (g : μ = μ') (h : Holds T p) : Holds (e.mpr T) p := by
  subst μ'
  exact h

theorem run (F : Process X) (s : Request) (move : ∀ j x, Trace (F.step j x) b)
    (ok : ∀ j x, Holds (move j x) (All f)) (k : ℕ) :
    Holds (Trace.run F (Trace.once F.initial s) move k) (Start f s) := by
  induction k with
  | zero =>
    rw [Trace.run]
    apply relax
    apply map
    exact record [s] le_rfl ⟨[],rfl,empty⟩
  | succ k ih =>
    rw [Trace.run]
    apply relax
    refine bind (q := All f) (r := Start f s) _ (Trace.advance F move k) ih ?_ ?_
    · rintro (_ | x)
      · exact skip
      · exact ok k x
    · rintro _ ys ⟨xs,rfl,h⟩ g
      exact ⟨xs ++ ys,rfl,append _ _ h g⟩

variable {σ : Type} {d : ℕ} (W : Packets σ d) (A : GraphInteraction.Prover σ d)
    (P : BitProtocol) (n j : ℕ)
    (send : ∀ j e t v x, f (W.send j e t v x))
    (answer : ∀ j t b x, f (W.answer j t b x))

include send in
theorem bits (e : Edge d) (prev : Commitments d) (coins : Bits (P.receiverCoins n))
    (k : ℕ) (t : Transcript) (x : σ) :
    Holds (W.bits A P n j e prev coins k t x) (All f) := by
  induction k generalizing t x with
  | zero => rw [Packets.bits]; exact skip
  | succ k ih =>
    rw [Packets.bits]
    refine cast ?_ ?_
    · rw [GraphInteraction.Prover.bitRounds]
    apply relax
    refine concat _ _ ?_ ?_
    · exact once (send _ _ _ _ _)
    · rintro (_ | ⟨m,y⟩)
      · exact skip
      · exact ih _ y

include send in
theorem edges (es : List (Edge d)) (t : Commitments d) (x : σ) :
    Holds (W.edges A P n j es t x) (All f) := by
  induction es generalizing t x with
  | nil => rw [Packets.edges]; exact skip
  | cons e es ih =>
    rw [Packets.edges]
    refine cast ?_ ?_
    · rw [GraphInteraction.Prover.commitEdges]
    apply relax
    refine concat _ _ skip ?_
    intro coins
    refine concat _ _ ?_ ?_
    · exact bits W A P n j send _ _ coins _ _ _
    · rintro (_ | ⟨u,y⟩)
      · exact skip
      · exact ih _ y

variable (check : Commitments d → Bool → Message → Bool)

include send answer in
theorem round (x : σ) : Holds (W.round A P n j check x) (All f) := by
  simp only [Packets.round,GraphInteraction.Prover.round,GraphInteraction.Prover.commit,id_eq]
  refine concat _ _ ?_ ?_
  · exact edges W A P n j send _ _ _
  · intro h
    apply relax
    refine concat _ _ skip ?_
    intro b
    rcases h with _ | ⟨t,y⟩
    · exact skip
    · exact once (answer _ _ _ _)

include send answer in
theorem execute (μ : PMF σ) (s : Request) (k : ℕ) :
    Holds (W.execute A P n check μ s k) (Start f s) := by
  unfold Packets.execute
  apply map
  apply run
  exact fun j x => round W A P n j send answer check x

end Shape

namespace Prover

open CircuitModel (Frame)
open CircuitInteractionCost.Graph (calls)
open SharedOpeningProgram (Query)
open ArgumentReduction RelationExecution

def Invocation (n : ℕ) : Request → Prop
  | .invoke _ w => Frame n w ∧ w.take 1 = [true]
  | _ => False

variable {K : ReductionModel} {R : Relation} (A : Prover R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol)

def first (n : ℕ) (x : Message) :=
  (Query.start n ⟨x,D.target n x,0,fun _ => [],[],0⟩).encode

theorem branch_shape (n : ℕ) (s : FalseSample R) :
    Shape.Holds (A.branch D P n s)
      (Shape.Start (Invocation n) (.observe (first D n s.statement))) := by
  unfold branch
  apply Shape.execute
  · exact fun _ _ _ _ _ => ⟨Frame.send _ _ _ _,rfl⟩
  · exact fun _ _ _ _ => ⟨Frame.answer _ _ _,rfl⟩

end Prover
end
end OwfCommit.CircuitFreshGraph
