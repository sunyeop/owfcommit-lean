import V19LengthProofRead
import V19PadProofNormalize

/-! Embed the family in a square bit domain. A uniform input has an exactly uniform prefix, and a successful padded output determines a successful prefix. -/
namespace OwfCommit.V19LengthProofField

open V19LengthProofRead (initial)
open V19Parameters (pad pad_width)
open V19HashProofValid (sized of_sized)
open V19PadProofInput (Transform)
open V19PaddedFairTape (split)
open V19FairTapeMachine (append_cells)
open TwoPhaseCommitment (splitTape)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {a b : ℕ}

theorem extract (h : a ≤ b) (x : Bits b) :
    List.ofFn (initial h x) = (List.ofFn x).take a := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i l r
    simp [initial]

def zeros (h : a ≤ b) (x : Bits a) : Bits b := sized (pad b x) (pad_width h x)

theorem recover (h : a ≤ b) (x : Bits a) : initial h (zeros h x) = x := by
  apply List.ofFn_injective
  rw [extract,zeros,of_sized,pad,List.take_left' List.length_ofFn]

theorem used (h : a ≤ b) (x : Bits b) : initial h x = (V19PaddedFairTape.split h x).1 := by
  have aux (t : ℕ) (eq : b = a + t) :
      initial h x = (splitTape a t (Equiv.cast (congrArg Bits eq) x)).1 := by
    subst b
    rfl
  exact aux (b-a) (Nat.add_sub_of_le h).symm

theorem used_inv (h : a ≤ b) (x : Bits a) (t : Bits (b-a)) :
    initial h ((V19PaddedFairTape.split h).symm (x,t)) = x := by
  rw [used,Equiv.apply_symm_apply]

theorem average (h : a ≤ b) {Y : Type} (K : Bits a → PMF Y) :
    (PMF.uniformOfFintype (Bits b)).bind (fun x => K (initial h x)) =
    (PMF.uniformOfFintype (Bits a)).bind K := by
  rw [V19PaddedFairTape.bind_split h]
  simp only [used_inv,PMF.bind_const]

variable {d v : ℕ → ℕ} (f : FunctionFamily d) (L : ∀ n, n ≤ v n) (D : ∀ n, d n ≤ v n)

def promote : Transform d v := fun n y => zeros (D n) y

def square : Transform v v := fun n x => promote D n (f n (initial (L n) x))

theorem equal_iff (n : ℕ) (x y : Bits (v n)) :
    square f L D n x = square f L D n y ↔ f n (initial (L n) x) = f n (initial (L n) y) := by
  unfold square promote
  exact (Function.LeftInverse.injective (recover (D n))).eq_iff

end OwfCommit.V19LengthProofField
