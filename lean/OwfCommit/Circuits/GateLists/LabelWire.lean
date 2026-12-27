import OwfCommit.Circuits.GateLists.LabelProjector
import OwfCommit.Circuits.Control.DeferStep

/-!
# Physical location of the measured bit

The physical input consists of clean output wires, the public field,
the unmodified opening index and clean scratch. After the computation
the output contains the bit, the exact witness, a delimiter and zeros.
The two measured projectors use just wire zero of this register.
-/
namespace OwfCommit.CircuitLabel.Implementation

open FrontierCircuit (Device)
open FrontierCircuit.Control (Static)
open CircuitClassical (data output source_desc target_desc law)
open FiniteGateSet (basis)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2500

variable {A : Device} (L : Implementation A) (n : ℕ) (t : Transcript)
    (c : Message) (p : ℕ)

theorem clean_desc (i : Fin (2^p)) :
    raw (L.clean n t c p i) =
      List.replicate (L.capacity (width A n p) + 1) false ++ (publicWord A n t c ++ raw i) ++
        List.replicate (L.array.extra (width A n p)) false := by
  rw [raw,L.clean_at,source_desc,wires_list,data,Nat.zero_add,Nat.add_zero]

theorem written_desc (i : Fin (2^p)) :
    let a := A.denote.label n t c i.val
    let b := L.capacity (width A n p)
    raw (L.written n t c p i) =
      ((a.1 :: a.2) ++ (true :: List.replicate (b - (a.1 :: a.2).length) false)) ++
        (publicWord A n t c ++ raw i) ++ List.replicate (L.array.extra (width A n p)) false := by
  dsimp only
  let v := List.ofFn (wires A n t c i)
  let b := L.capacity (width A n p)
  have size : (evaluate A v).length ≤ b := by
    simpa only [v,b,List.length_ofFn] using L.correct.bound v
  have padded := CircuitNP.seed_take (v := b) (k := b+1) (evaluate A v)
    (Nat.lt_succ_of_le size) le_rfl
  rw [List.take_of_length_le (by rw [List.length_ofFn]),
    show b+1-(evaluate A v).length-1 = b-(evaluate A v).length by omega] at padded
  unfold v b at padded
  rw [raw,L.written_at,target_desc,output,padded,evaluate_wires,wires_list]

/-- A test on an individual basis input uses the external Cslib
measurement law, independently of the coherent challenge theorem. -/
theorem law_eq (i : Fin (2^p)) :
    law L.array (width A n p) (wires A n t c i) =
      PMF.pure ((A.denote.label n t c i.val).1 :: (A.denote.label n t c i.val).2) := by
  rw [L.correct.law_eq,evaluate_wires]

def first (n p : ℕ) : Fin (L.size n p) :=
  ⟨0,by simp only [size,Static.wires,data]; omega⟩

private theorem head_raw {q : ℕ} (j : Fin (2^q)) (k : Fin q) (h : k.val = 0) :
    (raw j).headD false = (basis q).symm j k := by
  cases q with
  | zero => exact Fin.elim0 k
  | succ q =>
    have e : k = 0 := Fin.ext h
    rw [e,raw,List.ofFn_succ]
    rfl

theorem bit_wire (j : Fin (2^L.size n p)) :
    L.bit n p j = (basis _).symm j (L.first n p) :=
  head_raw j _ rfl

/-- Once the protocol has projected onto acceptance, the remaining
test is the ordinary computational basis measurement of one qubit. -/
theorem physical_wire (P : BitProtocol) (b : Bool) :
    L.physical n t p P (some b) =
      CircuitDefer.projection (L.first n p) b * L.physical n t p P none := by
  ext i j : 1
  rw [CircuitDefer.projection,Matrix.diagonal_mul,← L.bit_wire]
  by_cases h : i = j
  · subst j
    by_cases bit : L.bit n p i = b
    · simp [physical,projection,accepts,bit]
    · simp [physical,projection,accepts,bit]
  · simp [physical,projection,h]

end
end OwfCommit.CircuitLabel.Implementation
