import OwfCommit.Simulation.Coherent.Scatter
import OwfCommit.Simulation.Coherent.Column
import OwfCommit.Circuits.Arithmetic.Native

/-! The physical layout keeps a fixed header, a unary stage counter, immutable random coins and a separate outcome slot for each scheduled measurement. -/
namespace OwfCommit.CoherentSimulationShape

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open VerifierInputLoad (instructions gatesOf cast_raw)
open CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open RoundSchedulePlan (pad bytes Plan)
open StackProgramCode (Word)
open ProverResponseLaw (insert)
open CanonicalFlagCoordinates (basis_append_val)
open GateStream (rawStep)
open scoped Classical
open CoherentSimulationPad (zeros memory port port_basis port_inj ports widen widened_code entry slice pad_index)
open CoherentSimulationPlace (Map Sync)
open CoherentSimulationScatter (desc)
open GateStreamCodeLayer (sizeOfBank layer)
open GateStreamCodeLaw (program)
open UniformWordMachine (Machine)
open ReversibleOWF (qubits capacity registers compileAtWidth)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Setup where
  p : ℕ
  k : ℕ
  t : ℕ
  c : ℕ
  header : Word

def zeroes (n : ℕ) := List.replicate n false

@[simp] theorem zeroes_len (n : ℕ) : (zeroes n).length = n := List.length_replicate

theorem zeroes_add (m n : ℕ) : zeroes (m+n) = zeroes m ++ zeroes n := List.replicate_add ..

theorem of_zero (n : ℕ) : List.ofFn (zeros n) = zeroes n := by
  exact List.ofFn_const _ _

def bits (n : ℕ) (x : Word) : Bits n := fun i => x[i.val]?.getD false

theorem of_bits {s : Word} {n : ℕ} (h : s.length = n) : List.ofFn (bits n s) = s := by
  subst n
  apply List.ext_getElem
  · simp
  · intro i hi hv
    simp [bits,hv]

variable (B : Setup) (M : Machine)

abbrev bank := sizeOfBank (B.p+B.k) B.k
abbrev reads := B.header.length + (B.t+1) + B.c + B.t*B.k
abbrev outputs := 1 + bank B

abbrev work := (M.fuel (reads B)+1) * ReversibleTransducerStep.width M.program (capacity M (reads B))
abbrev localWidth := qubits M (reads B) (outputs B)
abbrev workspace := 1 + localWidth B M + 1
abbrev physical := B.p + workspace B M + 2

theorem local_eq : localWidth B M = reads B + work B M + outputs B + 1 := rfl

theorem work_eq : workspace B M = 1 + (reads B + work B M + outputs B + 1) + 1 := rfl

def clock (j : ℕ) := List.replicate j true ++ zeroes (B.t+1-j)

def input (x : Bits B.c) (j : ℕ) (h : List (Bits B.k)) :=
  B.header ++ clock B j ++ List.ofFn x ++ bytes h ++ zeroes ((B.t-h.length)*B.k)

theorem clock_length {j : ℕ} (valid : j ≤ B.t) : (clock B j).length = B.t+1 := by
  simp only [clock,List.length_append,List.length_replicate,zeroes_len]
  omega

theorem input_length {j : ℕ} (hj : j ≤ B.t) (x : Bits B.c) {h : List (Bits B.k)} (hh : h.length ≤ B.t) :
    (input B x j h).length = reads B := by
  simp only [input,List.length_append,clock_length B hj,List.length_ofFn,RoundSchedulePlan.bytes_length,
    zeroes_len,Nat.sub_mul,reads]
  have := Nat.mul_le_mul_right B.k hh
  omega

def traceWord (a : Bool) (x : Bits B.c) (j : ℕ) (h : List (Bits B.k)) (out : Bits (outputs B)) :=
  a :: (input B x j h ++ zeroes (work B M) ++ List.ofFn out ++ [false,false])

theorem trace_length (a : Bool) {j : ℕ} (hj : j ≤ B.t) (x : Bits B.c) {h : List (Bits B.k)}
    (hh : h.length ≤ B.t) (out : Bits (outputs B)) :
    (traceWord B M a x j h out).length = workspace B M := by
  simp only [traceWord,List.length_cons,List.length_append,input_length B hj x hh,zeroes_len,
    List.length_ofFn,List.length_nil,work_eq]
  omega

variable {d : ℕ}

def place (dim : 2^B.p = d) (w : Word) : Fin d ↪ Fin (2^physical B M) :=
  let z := basis _ (bits (workspace B M) w)
  ⟨fun i => CanonicalFlagCoordinates.address dim.ge (finProdFinEquiv (i,z)),by
    intro i j h
    exact congrArg Prod.fst (finProdFinEquiv.injective
      ((CanonicalFlagCoordinates.address dim.ge).injective h))⟩

def lead (dim : 2^B.p = d) (i : Fin d) : Word := false :: false :: List.ofFn (memory dim i)

@[simp] theorem lead_length (dim : 2^B.p = d) (i : Fin d) : (lead B dim i).length = 2+B.p := by
  simp [lead]; omega

theorem desc_place (dim : 2^B.p = d) (w : Word) (len : w.length = workspace B M) (i : Fin d) :
    desc (place B M dim w i) = lead B dim i ++ w := by
  unfold place desc
  simp only [Function.Embedding.coeFn_mk,CanonicalFlagCoordinates.basis_address,
    Equiv.symm_apply_apply,List.ofFn_cons,List.ofFn_fin_append,of_bits len,lead,List.cons_append]
  rfl

abbrev atState (dim : 2^B.p = d) (a : Bool) (x : Bits B.c) (j : ℕ)
    (hist : List (Bits B.k)) (out : Bits (outputs B)) :=
  place B M dim (traceWord B M a x j hist out)

theorem desc_state (dim : 2^B.p = d) (a : Bool) (x : Bits B.c) {j : ℕ} (hj : j ≤ B.t)
    {hist : List (Bits B.k)} (hh : hist.length ≤ B.t) (out : Bits (outputs B)) (i : Fin d) :
    desc (atState B M dim a x j hist out i) =
      lead B dim i ++ traceWord B M a x j hist out :=
  desc_place B M dim _ (trace_length B M a hj x hh out) i

end

end OwfCommit.CoherentSimulationShape
