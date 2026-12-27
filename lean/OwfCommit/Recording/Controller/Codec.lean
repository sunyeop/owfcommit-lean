import OwfCommit.Hashing.TargetReduction.Update

/-! Fixed-width classical storage for the live root candidate lists. The
auxiliary source log belongs to the semantics only and is not an input. -/
namespace OwfCommit.RecorderControllerCodec

open StackProgramCode WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmBit WordAlgorithmGrowth WordAlgorithmRelease
open TargetReductionMatrix (Num BitCode read_row)
open GateArithmeticPacket (cat)
open NativeTargetHash
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Table (c w b : ℕ) := Fin c → Fin w → Option (Bits b)
abbrev length (c w b : ℕ) := c * (w * (b+1))

variable {c w b : ℕ}

def cell : Option (Bits b) → Bits (b+1)
  | none => fun _ => false
  | some x => Fin.cons true x

def row (r : Fin w → Option (Bits b)) : Bits (w*(b+1)) := pack (fun j => cell (r j))

def stored (t : Table c w b) : Bits (length c w b) := pack (fun i => row (t i))

def encode (t : Table c w b) : Word := List.ofFn (stored t)

@[simp] theorem encode_length (t : Table c w b) : (encode t).length = length c w b :=
  List.length_ofFn

theorem injective_cell : Function.Injective (@cell b) := by
  rintro (_ | x) (_ | y) h
  · rfl
  · simpa [cell] using congrFun h 0
  · simpa [cell] using congrFun h 0
  · exact congrArg some (funext fun i => by simpa [cell] using congrFun h i.succ)

theorem injective : Function.Injective (@encode c w b) := by
  intro t t' h
  have he : stored t = stored t' := List.ofFn_injective h
  have rows := pack.injective he
  funext i j
  exact injective_cell (congrFun (pack.injective (congrFun rows i)) j)

theorem blank : encode (fun _ : Fin c => fun _ : Fin w => (none : Option (Bits b))) =
    List.replicate (length c w b) false := by
  have eq : stored (fun _ : Fin c => fun _ : Fin w => (none : Option (Bits b))) =
      (fun _ => false) := rfl
  rw [encode,eq,List.ofFn_const]

theorem replace (t : Table c w b) (i : Fin c) (z : Fin w → Option (Bits b)) :
    stored (Function.update t i z) =
    pack (Function.update (fun j => row (t j)) i (row z)) := by
  apply congrArg pack
  funext j
  by_cases h : j = i <;> simp [h]

variable {X : Type} {r copies slots width : X → ℕ} {u : X → Word}
  {t : ∀ x, Table (copies x) (slots x) (width x)}
  {i : ∀ x, Fin (copies x)} {j : ∀ x, Fin (slots x)}

theorem initial (input : Fits r u) (C : Num r u copies) (W : Num r u slots)
    (B : Num r u width) :
    Computes r u (fun x => encode (fun _ : Fin (copies x) =>
      fun _ : Fin (slots x) => (none : Option (Bits (width x))))) := by
  simp only [blank]
  exact uniformBits input (times input C (times input W (plus input B (number input 1)))) false

theorem read (input : Fits r u) (W : Num r u slots) (B : Num r u width)
    (T : Computes r u (fun x => encode (t x))) (I : Num r u (fun x => (i x).val))
    (J : Num r u (fun x => (j x).val)) :
    Computes r u (fun x => List.ofFn (cell (t x (i x) (j x)))) := by
  have D := plus input B (number input 1)
  have entries := read_row (M := fun x k => row (t x k)) (i := i) input T I (times input W D)
  exact read_row (M := fun x k => cell (t x (i x) k)) (i := j) input entries J D

theorem update {z : ∀ x, Fin (slots x) → Option (Bits (width x))}
    (input : Fits r u) (C : Num r u copies)
    (T : Computes r u (fun x => encode (t x))) (I : Num r u (fun x => (i x).val))
    (Z : Computes r u (fun x => List.ofFn (row (z x)))) :
    Computes r u (fun x => encode (Function.update (t x) (i x) (z x))) := by
  simp only [encode,replace]
  exact TargetReductionUpdate.update (M := fun x k => row (t x k)) (i := i)
    (y := fun x => row (z x)) input C I T Z

end
end OwfCommit.RecorderControllerCodec
