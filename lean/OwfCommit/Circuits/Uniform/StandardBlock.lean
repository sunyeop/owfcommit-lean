import OwfCommit.Circuits.Uniform.StandardControl
import OwfCommit.Circuits.Turing.TMReverseNetwork

/-!
# Removing online control with a polynomial-time uniform block

The generator reads unary input length. A block leaves its classical
input unchanged and the work register clean. Its matrix identity is
strong enough to preserve off-diagonal entries between different
classical sectors and an arbitrary external reference.
-/
namespace OwfCommit.CircuitStandardControl

open CircuitTMReverse (Uniform Transduces transduces_iff)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open WordAlgorithmPair (pack pair bounded head tail)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmGrowth (self Poly)
open WordAlgorithmFlush (fits_of_computes)
open UniformWordMachine (Machine)
open StackProgramUnary (ones)
open CircuitInverter (Sized sized_iff)
open CircuitBasis (publicFits extra fixed input action prepare)
open SimulatorCost (run)
open ProverResponseLaw (insert)
open RewindCircuit (extend extend_mul)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

def layout {w : ℕ} (q a : ℕ) (g : Steps w) :=
  pack q (pack a (serial encodeStep (g.map rawStep)))

structure Block (q : ℕ → ℕ) where
  scratch : ℕ → ℕ
  gate : ∀ n, Steps (q n + (n + scratch n))
  uniform : Uniform (fun n => layout (q n) (scratch n) (gate n))

variable {q : ℕ → ℕ}

namespace Block

variable (B : Block q)

def size (n : ℕ) := q n + (n + B.scratch n) + (B.gate n).length

theorem polynomial : Poly id B.size := by
  obtain ⟨M,ok⟩ := B.uniform.stack
  refine ((self id).add ((self id).fuel M)).mono (fun n => ?_)
  obtain ⟨r,h,out⟩ := ok n
  have le := (M.run_bounds h).1.trans (M.run_bounds h).2
  rw [out] at le
  simp only [layout,serial,WordAlgorithmPair.pack_len,List.length_map] at le
  unfold size
  simp only [id_eq]
  omega

/-- This is the target property of the compiler. -/
def Implements (W : Operations q) : Prop :=
  ∀ n x, run (B.gate n) * insert (input (q n) (B.scratch n) x) =
    insert (input (q n) (B.scratch n) x) * run (W n x)

def place (n r : ℕ) (x y : Bits n) (ρ : Operator (2^(q n)*r)) :=
  extend r (insert (input (q n) (B.scratch n) x)) * ρ *
    (extend r (insert (input (q n) (B.scratch n) y)))ᴴ

variable {B} {W : Operations q}

theorem Implements.cross (h : B.Implements W) (n r : ℕ) (x y : Bits n)
    (ρ : Operator (2^(q n)*r)) :
    extend r (run (B.gate n)) * B.place n r x y ρ * (extend r (run (B.gate n)))ᴴ =
      B.place n r x y (extend r (run (W n x)) * ρ * (extend r (run (W n y)))ᴴ) := by
  let X := insert (input (q n) (B.scratch n) x)
  let Y := insert (input (q n) (B.scratch n) y)
  calc
    _ = extend r (run (B.gate n) * X) * ρ * (extend r (run (B.gate n) * Y))ᴴ := by
      simp only [place,X,Y,extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      unfold X Y
      rw [h n x,h n y]
      simp only [place,extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem Implements.joint (h : B.Implements W) (n r : ℕ)
    (ρ : Bits n → Bits n → Operator (2^(q n)*r)) :
    extend r (run (B.gate n)) * (∑ x, ∑ y, B.place n r x y (ρ x y)) *
        (extend r (run (B.gate n)))ᴴ =
      ∑ x, ∑ y, B.place n r x y (extend r (run (W n x)) * ρ x y * (extend r (run (W n y)))ᴴ) := by
  simp only [Matrix.mul_sum,Matrix.sum_mul,h.cross]

end Block

/-- A single layout for the full input space. Width and gate count
are bounded as consequences of generation, with no extra premise. -/
theorem compile {W : Operations q} (h : Generated W) :
    ∃ B : Block q, B.Implements W ∧ Poly id B.size := by
  obtain ⟨M,t,Q,T,bound,ok⟩ := selectors W h
  let a := fun n => extra M (q n) n (t n)
  let v := fun n => fixed M (q n) n (t n)
  have F := publicFits
  have I := identity (id : ℕ → ℕ) (digits id)
  have Z := (sized_iff _).mp Q
  obtain ⟨width,U⟩ := CircuitBasis.uniform M F Z I ((sized_iff _).mp T)
  have A : Computes id (digits id) (digits a) := by
    apply (WordAlgorithmSub.minus F (WordAlgorithmSub.minus F width Z) I).output
    intro n
    apply congrArg ones
    dsimp only [a,CircuitBasis.width,id_eq]
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  have P : Uniform (fun n => layout (q n) (a n) (v n)) :=
    CircuitTMReverse.Uniform.of_computes
      (WordAlgorithmPair.mk F Z (WordAlgorithmPair.mk F A U))
  let B : Block q := ⟨a,v,P⟩
  exact ⟨B,fun n x => action M (q n) n (t n) x (W n x) (bound n x) (ok n x),B.polynomial⟩

end
end OwfCommit.CircuitStandardControl
