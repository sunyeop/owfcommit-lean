import OwfCommit.Circuits.Uniform.CanonicalLaw
import OwfCommit.Circuits.Interactions.ExchangeBase
import OwfCommit.Circuits.GateLists.RoutingUniformShift

/-!
# A relocation with a separate workspace

The input and output areas of either circuit can overlap. The old
circuit occupies the interval starting at k. Both the input and output
areas exposed to a caller lie before this interval.
-/
namespace OwfCommit.CanonicalCircuit

open CircuitExchange (shift word act)
open VerifierInputWalk (Steps)
open CircuitWiring (rename)
open FiniteGateSet (basis)
open Cslib.Quantum (Circuit)
open FrontierCircuit (interpret)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {q p d n : ℕ}

structure Layout (q p d n : ℕ) where
  k : ℕ
  src : ℕ
  dst : ℕ
  input : ℕ
  output : ℕ
  inside : k+q ≤ p
  srcFit : src+d ≤ k
  dstFit : dst+n ≤ k
  inputFit : input+d ≤ q
  outputFit : output+n ≤ q

namespace Layout

variable (L : Layout q p d n)

def wires := shift p L.k q L.inside

@[simp] theorem wires_val (j : Fin q) : (L.wires j).val = L.k + j.val := rfl

theorem inLow : L.src+d ≤ L.k+L.input :=
  L.srcFit.trans (Nat.le_add_right _ _)

theorem outLow : L.dst+n ≤ L.k+L.output :=
  L.dstFit.trans (Nat.le_add_right _ _)

theorem inHigh : L.k+L.input+d ≤ p := by
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left L.inputFit _).trans L.inside

theorem outHigh : L.k+L.output+n ≤ p := by
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left L.outputFit _).trans L.inside

def bring : Steps p := word p L.src (L.k+L.input) d L.inLow L.inHigh

def send : Steps p := word p L.dst (L.k+L.output) n L.outLow L.outHigh

def pre := act p L.src (L.k+L.input) d L.inLow L.inHigh

def post := act p L.dst (L.k+L.output) n L.outLow L.outHigh

def circuit (w : Steps q) := (L.bring ++ rename L.wires w) ++ L.send

theorem size (w : Steps q) :
    (L.circuit w).length = 3*d + w.length + 3*n := by
  simp only [circuit,bring,send,List.length_append,CircuitExchange.length,CircuitWiring.length_rename]

theorem scatter_load (x : Bits d) :
    scatter L.wires (load q L.input x) = load p (L.k+L.input) x := by
  have hi := L.inputFit
  funext i
  by_cases zone : L.k+L.input ≤ i.val ∧ i.val < L.k+L.input+d
  · let j : Fin d := ⟨i.val-(L.k+L.input), by omega⟩
    let t : Fin q := ⟨L.input+j.val,by omega⟩
    have h : i = L.wires t := by
      apply Fin.ext
      simp only [wires_val,t,j]
      omega
    rw [h,scatter_bit,show t = ⟨L.input+j.val,by omega⟩ from rfl,
      load_bit _ L.inputFit x j]
    have e : L.wires ⟨L.input+j.val,by omega⟩ =
        ⟨L.k+L.input+j.val,by have := L.inHigh; omega⟩ := by
      apply Fin.ext
      simp only [wires_val,Nat.add_assoc]
    rw [e,load_bit _ L.inHigh x j]
  · rw [load_zero (L.k+L.input) x i (by omega)]
    by_cases h : i ∈ Set.range L.wires
    · obtain ⟨t,rfl⟩ := h
      simp only [wires_val] at zone
      rw [scatter_bit,load_zero _ _ _ (by omega)]
    · exact scatter_zero _ _ _ h

end Layout
end
end OwfCommit.CanonicalCircuit
