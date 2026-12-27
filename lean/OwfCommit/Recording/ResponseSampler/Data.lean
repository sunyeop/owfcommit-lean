import OwfCommit.Circuits.MeasuredPrograms.Spec
import OwfCommit.OneWayness.Normalization.Input
import OwfCommit.Recording.ResponseSampler.Local

/-! Rebase a finite controller on new classical inputs and split its chronological record without ambiguity. -/
namespace OwfCommit.ResponseSamplerData

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type} {r k t : X → ℕ} {u : X → Word}
    {s : Y → ℕ} {v : Y → Word} {q : Z → ℕ} {w : Z → Word}

structure Access (r : X → ℕ) (u : X → Word) (s : Y → ℕ) (v : Y → Word)
    (a : Y → X) : Prop where
  fit : Fits s v
  scale : Poly s (fun y => r (a y))
  read : Computes s v (fun y => u (a y))

variable {a : Y → X} {b : Z → Y}

theorem Access.get (H : Access r u s v a) {f : X → Word} (A : Computes r u f) :
    Computes s v (fun y => f (a y)) :=
  H.read.compose (f := a) A H.scale

theorem Access.restrict (H : Access r u s v a) (b : Z → Y) :
    Access r u (fun z => s (b z)) (fun z => v (b z)) (fun z => a (b z)) :=
  ⟨H.fit.restrict b,H.scale.restrict b,H.read.restrict b⟩

theorem Access.same (h : Fits r u) : Access r u r u id :=
  ⟨h,self r,identity _ _⟩

structure Slots (r : X → ℕ) (u : X → Word) {k : X → ℕ} (h : ∀ x, List (Bits (k x))) : Prop where
  data : Computes r u (fun x => bytes (h x))
  count : Computes r u (digits fun x => (h x).length)

variable {h : ∀ x, List (Bits (k x))}

theorem Slots.pull (H : Slots r u h) (A : Access r u s v a) :
    Slots s v (fun y => h (a y)) := ⟨A.get H.data,A.get H.count⟩

theorem Slots.restrict (H : Slots r u h) (p : Y → X) :
    Slots (fun y => r (p y)) (fun y => u (p y)) (fun y => h (p y)) :=
  ⟨H.data.restrict p,H.count.restrict p⟩

theorem chunks {m : ℕ} (g : List (Bits m)) (j : ℕ) (hj : j ≤ g.length) :
    (bytes g).take (j*m) = bytes (g.take j) ∧
      (bytes g).drop (j*m) = bytes (g.drop j) := by
  have eq : bytes g = bytes (g.take j) ++ bytes (g.drop j) := by
    rw [bytes,bytes,bytes,← List.flatMap_append,List.take_append_drop]
  have len : (bytes (g.take j)).length = j*m := by
    rw [RoundSchedulePlan.bytes_length,List.length_take,min_eq_left hj]
  rw [eq,List.take_left' len,List.drop_left' len]
  exact ⟨rfl,rfl⟩

theorem Slots.split (H : Slots r u h) (fit : Fits r u)
    (K : Computes r u (digits k)) (T : Computes r u (digits t)) (le : ∀ x, t x ≤ (h x).length) :
    Slots r u (fun x => (h x).take (t x)) ∧ Slots r u (fun x => (h x).drop (t x)) := by
  have count := times fit T K
  refine ⟨⟨(take fit H.data count).output fun x => (chunks _ _ (le x)).1,?_⟩,
    ⟨(drop fit H.data count).output fun x => (chunks _ _ (le x)).2,?_⟩⟩
  · exact numEq T (fun x => by simp [le x])
  · exact numEq (minus fit H.count T) (fun _ => List.length_drop.symm)

theorem Access.trans (H : Access r u s v a) (G : Access s v q w b) :
    Access r u q w (fun i => a (b i)) :=
  ⟨G.fit,H.scale.compose (a := b) G.scale, G.get H.read⟩

structure Serves (r : X → ℕ) (u : X → Word) {d k : X → ℕ} {α : X → Type}
    (P : ∀ x, Plan (α x) (d x) (k x)) (t : X → ℕ) (enc : ∀ x, α x → Word) : Prop where
  command : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
    (h : ∀ y, List (Bits (k (a y)))), Access r u s v a → Slots s v h →
      (∀ y, (h y).length < t (a y)) →
      Commands s v (fun y => gatesOf ((P (a y)).word (h y)))
  output : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
    (h : ∀ y, List (Bits (k (a y)))), Access r u s v a → Slots s v h →
      (∀ y, (h y).length = t (a y)) →
      Computes s v (fun y => enc (a y) ((P (a y)).output (h y)))

variable {d : X → ℕ} {α β : X → Type} {P : ∀ x, Plan (α x) (d x) (k x)}
    {enc : ∀ x, α x → Word}

theorem Serves.pull (H : Serves r u P t enc) (A : Access r u s v a) :
    Serves s v (fun y => P (a y)) (fun y => t (a y)) (fun y => enc (a y)) where
  command _b h G := H.command _ h (A.trans G)
  output _b h G := H.output _ h (A.trans G)

end
end OwfCommit.ResponseSamplerData
