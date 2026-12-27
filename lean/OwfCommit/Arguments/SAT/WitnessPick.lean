import OwfCommit.Arguments.SAT.Input
import OwfCommit.Arguments.GraphAccess.Basic
import OwfCommit.Recording.ResponseSampler.Data

/-! A clause is visited in the first row whose chosen literal satisfies it.
A clause with no such literal contributes no visit. -/
namespace OwfCommit.Sat.WitnessUniform

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus)
open WordAlgorithmMul (times)
open WordAlgorithmRelease (literal)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (table)
open GateArithmeticTable (room source extended index)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks transfer natLt iteWord)
open ResponseSamplerData (Access)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {r v c : X → ℕ} {u : X → Word}
    {F : ∀ x, Formula (v x) (c x)} {s : ∀ x, Assignment (v x)}
    {m : Y → ℕ} {w : Y → Word} {p : Y → X}

abbrev Num {Z : Type} (r : Z → ℕ) (u : Z → Word) (k : Z → ℕ) := Computes r u (digits k)

theorem constant (h : Fits r u) (k : ℕ) : Num r u (fun _ => k) :=
  WordAlgorithmJoin.number h k

theorem atIndex {n : X → ℕ} (h : Fits r u) (N : Num r u n) :
    Access r u (source n r) (extended n u) (fun z : Range n => z.1) :=
  ⟨room h N,(self r).restrict _,WordAlgorithmPair.tail (room h N)⟩

variable (h : Input r u v c F) (a : Values r u v s)
    (A : Access r u m w p)
    (i : ∀ y, Fin (v (p y)+1)) (j : ∀ y, Fin (c (p y)))

include h a A

theorem holds (I : Num m w (fun y => (i y).val)) (J : Num m w (fun y => (j y).val)) :
    Checks m w (fun y => F (p y) (i y) (j y) (s (p y) (i y)) = true) := by
  have V := a p i A.fit A.scale A.read I
  exact (h.literal p i j _ A.fit A.scale A.read I J V).output (fun _ => by simp)

theorem selected (I : Num m w (fun y => (i y).val)) (J : Num m w (fun y => (j y).val)) :
    Checks m w (fun y => Pick (F (p y)) (s (p y)) (i y) (j y)) := by
  let n := fun y => v (p y)+1
  have N : Num m w n := plus A.fit (A.get h.vars) (constant A.fit 1)
  have H := atIndex A.fit N
  have K := index A.fit N
  have E := holds h a (A.trans H) (fun t : Range n => t.2) (fun t => j t.1) K (H.get J)
  have B := WordAlgorithmPredicate.not H.fit
    (WordAlgorithmPredicate.and H.fit (natLt H.fit K (H.get I)) E)
  have U := GraphAccessBasic.allFin (p := fun y (t : Fin (n y)) =>
    ¬ (t.val < (i y).val ∧ F (p y) t (j y) (s (p y) t) = true)) A.fit N B
  apply transfer (WordAlgorithmPredicate.and A.fit (holds h a A i j I J) U)
  intro y
  simp [Pick,n]

end
end OwfCommit.Sat.WitnessUniform
