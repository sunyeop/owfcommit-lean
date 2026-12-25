import V19PadProofInput
import V19CoherentProofShape

/-! A uniform finite classical routine acting on the original public input
and a basis row of the emitted sampler. Only the input length and index
widths are needed to locate the original flag and payload. -/
namespace OwfCommit.V19OutputProofTask
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19UniformInverter (backend inputWord QuantumCode Readout PhysicalStep)
open V19PadProofInput (Uniform wire_eq)
open TwoPhaseCommitment (splitTape)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open V19CoherentProofShape (bits of_bits)

variable {a b v : ℕ → ℕ} {q n : ℕ}

def header (n : ℕ) (x : Bits (a n)) := bits (n+1+a n) (inputWord n x)

theorem header_eq (n : ℕ) (x : Bits (a n)) :
    List.ofFn (header (a := a) n x) = inputWord n x :=
  of_bits (V19UniformInverter.inputWord_length _ _)

def payload {R : Readout} (fit : R.Fits (b n) q) (y : Bits q) : Bits (b n) :=
  fun i => y ⟨R.first+i.val,(Nat.add_lt_add_left i.isLt _).trans_le fit.2.1⟩

abbrev raw (f : ∀ n, Bits (a n) → Bits (b n) → Bits (v n)) :
    V19PadProofInput.Transform (fun n => a n+b n) v :=
  fun n x => let p := splitTape _ _ x; f n p.1 p.2

structure Case (a b : ℕ → ℕ) (R : Readout) where
  n : ℕ
  x : Bits (a n)
  q : ℕ
  fit : R.Fits (b n) q
  y : Bits q

variable {R : Readout}

abbrev Case.m (i : Case a b R) := i.n+1+a i.n+i.q
abbrev Case.row (i : Case a b R) := Fin.append (header (a := a) i.n i.x) i.y
abbrev Case.src (i : Case a b R) := inputWord i.m i.row
abbrev Case.data (i : Case a b R) := List.ofFn i.x ++ List.ofFn i.y

variable (f : ∀ n, Bits (a n) → Bits (b n) → Bits (v n))

def answer (i : Case a b R) : Bits (v i.n+1) :=
  Fin.cons (i.y ⟨R.flag,i.fit.1⟩)
    (f i.n i.x (payload (b := b) (n := i.n) i.fit i.y))

def Correct (R : Readout) (M : Machine) :=
  ∀ i : Case a b R, Outputs M i.m i.src (List.ofFn (answer f i))

theorem row_word (i : Case a b R) : List.ofFn i.row = pack i.n i.data := by
  rw [Case.row,List.ofFn_fin_append,header_eq,wire_eq]
  simp only [pack,Case.data,List.append_assoc,List.cons_append]

theorem fetch (i : Case a b R) :
    ((List.ofFn i.y).drop R.first).take (b i.n) =
      List.ofFn (payload (b := b) (n := i.n) i.fit i.y) := by
  have hn := i.fit.2.1
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro j hj hv
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn,payload]

theorem controller (A : WidthCode a) (B : WidthCode b) (R : Readout)
    (uniform : Uniform (raw f)) : ∃ M : Machine, Correct f R M := by
  let X := Case a b R
  let r : X → ℕ := Case.m
  let u : X → Word := Case.src
  have budget : Fits r (fun i => List.ofFn i.row) :=
    (self r).mono (fun i => List.length_ofFn.le)
  have root := bounded (self r) budget
  have eq : pair r (fun i => List.ofFn i.row) = u := funext fun i => (wire_eq i.m i.row).symm
  have input : Fits r u := eq ▸ root
  have row : Computes r u (pair Case.n Case.data) :=
    ((V19RoutineProofPair.tail root).change (congrFun eq)).output row_word
  have fr := fits_of_computes row input
  have N := row.seq (V19RoutineProofPair.head fr)
  have D := row.seq (V19RoutineProofPair.tail fr)
  have K := V19RoutineProofWidth.invoke A input N
  have V : Computes r u (fun i => List.ofFn i.x) := by
    apply (take input D K).output
    exact fun _ => List.take_left' List.length_ofFn
  have Y : Computes r u (fun i => List.ofFn i.y) := by
    apply (drop input D K).output
    exact fun _ => List.drop_left' List.length_ofFn
  have flag := readBit (v := fun i : X => i.y) (i := fun i => ⟨R.flag,i.fit.1⟩) input Y
    (number input R.flag)
  let Z := fun i : X => payload (b := b) (n := i.n) i.fit i.y
  have T : Computes r u (fun i => List.ofFn (Z i)) :=
    (take input (drop input Y (number input R.first)) (V19RoutineProofWidth.invoke B input N)).output fetch
  have args : Computes r u (fun i => List.ofFn (Fin.append i.x (Z i))) :=
    (cat input V T).output (fun _ => (List.ofFn_fin_append ..).symm)
  have out := uniform (y := fun i : X => Fin.append i.x (Z i)) input N args
  have done : Computes r u (fun i => List.ofFn (answer f i)) := by
    apply (cat input flag out).output
    intro i
    have hp : splitTape (a i.n) (b i.n) (Fin.append i.x (Z i)) = (i.x,Z i) :=
      V19PadProofInput.split_append _ _
    simp only [raw,hp,List.singleton_append,answer,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    rfl
  exact machine done (fits_of_computes done input)

end
end OwfCommit.V19OutputProofTask

