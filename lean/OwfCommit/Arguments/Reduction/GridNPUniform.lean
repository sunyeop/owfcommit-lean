import OwfCommit.Arguments.Reduction.GridNPLayout
import OwfCommit.Arguments.Verification.NetUniformLookup
import OwfCommit.Machines.WordAlgorithms.Equal

/-! Uniform descriptors for the space-time network. The input row is
computed by taking one symbol of the framed public word. The remaining
rows and the final readout need only arithmetic on the gate address. -/

namespace OwfCommit.GridNP

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmMul (times)
open WordAlgorithmSub (minus)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmSum (modulo numEq)
open WordAlgorithmPredicate (Checks transfer iteWord natEq natLt)
open WordAlgorithmVector (finite_select)
open VerifierNetwork.Uniformity (min_code)
open HonestImplementationBits (len)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace Descriptor

variable {X α : Type} {u x : X → Word} {r i j t w f : X → ℕ} {k : ℕ}
    (d : Fits r u)

include d

theorem size (k : ℕ) (F : Computes r u (digits f)) :
    Computes r u (digits fun y => gridSize k (f y)) := by
  have side := plus d F (number d 1)
  exact times d (times d side side) (number d (k+1))

private theorem cell (H : Computes r u x) (J : Computes r u (digits j)) (b : Option Bool) :
    Checks r u (fun y => (joinWords (x y) [])[j y]? = b) := by
  have framed := WordAlgorithmSlice.join d H (literal d [])
  have word := WordAlgorithmSlice.take d (WordAlgorithmSlice.drop d framed J) (number d 1)
  apply transfer (WordAlgorithmEqual.words d word (literal d b.toList))
  intro y
  rw [← List.head?_drop]
  cases (joinWords (x y) []).drop (j y) <;> cases b <;> simp

private theorem choose {β : Type} [DecidableEq β] {P : X → Prop} [DecidablePred P]
    {a b : X → β} {z : β} (test : Checks r u P)
    (A : Checks r u (fun y => a y = z)) (B : Checks r u (fun y => b y = z)) :
    Checks r u (fun y => (if P y then a y else b y) = z) := by
  apply (iteWord d test A B).output
  intro y
  dsimp only
  split <;> rfl

variable (e : α ≃ Fin (k+1))

private theorem symbol [Fintype α] [DecidableEq α] (I : Computes r u (digits i))
    (z : Kind α) (g : α → Kind α) :
    Checks r u (fun y => g (tag e (i y)) = z) := by
  have code : Computes r u (digits fun y => (e (tag e (i y))).val) := by
    apply numEq (modulo d I (number d (k+1)))
    intro y
    simp [tag]
  exact finite_select (idx := fun y => tag e (i y)) (tag := fun a => (e a).val)
    (v := fun a _ => [decide (g a = z)]) d (Fin.val_injective.comp e.injective)
    code (fun a => literal d [decide (g a = z)])

private theorem data [Fintype α] [DecidableEq α] (I : Computes r u (digits i))
    (H : Computes r u x) (J : Computes r u (digits j)) (z : Kind α) :
    Checks r u (fun y =>
      Kind.fixed (tag e (i y)) ((joinWords (x y) [])[j y]?) = z) := by
  have fixed (b : Option Bool) := symbol d e I z (fun a => .fixed a b)
  apply (iteWord d (cell d H J (some true)) (fixed (some true))
    (iteWord d (cell d H J (some false)) (fixed (some false)) (fixed none))).output
  intro y
  dsimp only
  obtain ⟨v,hv⟩ : ∃ v : Option Bool, (joinWords (x y) [])[j y]? = v := ⟨_,rfl⟩
  cases v with
  | none => simp [hv]
  | some b => cases b <;> simp [hv]

private theorem advance [Fintype α] [DecidableEq α] (I : Computes r u (digits i))
    (J : Computes r u (digits j)) (z : Kind α) :
    Checks r u (fun y => Kind.advance (tag e (i y)) (j y == 0) = z) := by
  apply (iteWord d (natEq d J (number d 0)) (symbol d e I z (fun a => .advance a true))
    (symbol d e I z (fun a => .advance a false))).output
  intro y
  by_cases eq : j y = 0
  · simp [eq]
  · have no : (j y == 0) = false := Bool.eq_false_iff.mpr (by simpa using eq)
    simp [eq,no]

private theorem atNeighbour (J : Computes r u (digits j)) (p : Direction) :
    Computes r u (digits fun y => neighbour (j y) p) := by
  cases p with
  | top => exact number d 0
  | left => exact minus d J (number d 1)
  | here => exact J
  | right => exact plus d J (number d 1)

private theorem address (F : Computes r u (digits f)) (T : Computes r u (digits t))
    (J : Computes r u (digits j)) (z : α) :
    Computes r u (digits fun y => loc e (f y) (t y) (j y) z) :=
  plus d (times d (plus d (times d T (plus d F (number d 1))) J)
    (number d (k+1))) (number d (e z).val)

private theorem source_code (I : Computes r u (digits i)) (W : Computes r u (digits w))
    (F : Computes r u (digits f)) (S : Computes r u (digits fun y => start (x y)))
    (J : Computes r u (digits fun y => columnAt k (f y) (i y)))
    (T : Computes r u (digits fun y => timeAt k (f y) (i y))) (p : Port α) :
    Computes r u (digits fun y => source e (x y) (w y) (f y) (i y) p) := by
  have last := address d e F F (number d 0) p.2
  have prior := address d e F (minus d T (number d 1)) (atNeighbour d J p.1) p.2
  apply (iteWord d (natEq d I (size d k F)) (plus d W last)
    (iteWord d (natEq d T (number d 0)) (minus d J S) (plus d W prior))).output
  intro y
  dsimp only [source,digits]
  split <;> [rfl; split <;> rfl]

theorem access [Fintype α] [DecidableEq α] (H : Computes r u x)
    (I : Computes r u (digits i)) (W : Computes r u (digits w)) (F : Computes r u (digits f)) :
    (∀ z, Checks r u (fun y => gate e (x y) (w y) (f y) (i y) = z)) ∧
    (∀ p, Computes r u (digits fun y =>
      min (source e (x y) (w y) (f y) (i y) p) (w y + i y - 1))) := by
  have S : Computes r u (digits fun y => start (x y)) :=
    plus d (times d (number d 2) (len d H)) (number d 1)
  have row := WordAlgorithmSum.floor d I (number d (k+1))
  have side := plus d F (number d 1)
  have J : Computes r u (digits fun y => columnAt k (f y) (i y)) := modulo d row side
  have T : Computes r u (digits fun y => timeAt k (f y) (i y)) :=
    WordAlgorithmSum.floor d row side
  constructor
  · intro z
    exact choose d (natEq d I (size d k F)) (literal d [decide (Kind.output = z)])
      (choose d (natEq d T (number d 0))
        (choose d (natLt d J S) (data d e I H J z)
          (choose d (natLt d J (plus d S W)) (symbol d e I z Kind.raw)
            (symbol d e I z (fun a => .fixed a none)))) (advance d e I J z))
  · intro p
    exact min_code d (source_code d e I W F S J T p) (minus d (plus d W I) (number d 1))

end Descriptor

theorem uniform {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (e : α ≃ Fin (k+1))
    {w fuel : Message → ℕ} (hw : ∀ x, 0 < w x)
    (W : Computes List.length id (digits w)) (F : Computes List.length id (digits fuel)) :
    VerifierNetwork.Uniform (fun x => net e x (w x) (fuel x) (hw x)) := by
  have d : Fits (List.length (α := Bool)) id := self _
  refine ⟨W,Descriptor.size d k F,?_⟩
  intro X x r u i h H I _
  have B := fits_of_computes H h
  exact Descriptor.access h e H I (H.seq ((W.restrict x).raise B)) (H.seq ((F.restrict x).raise B))

end OwfCommit.GridNP
