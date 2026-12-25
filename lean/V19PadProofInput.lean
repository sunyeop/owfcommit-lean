import V19HonestProofClassical
import V19RoutineProofWidth
import V19PaddedFairTape

/-! Uniform preprocessing may read the entire image without any program that knows its length in advance. -/
namespace OwfCommit.V19PadProofInput

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram Code original append_cells)
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19UniformInverter (backend inputWord QuantumCode ClassicalCode)
open V19PooledInverterSynthesis (Polynomial)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d e w : ℕ → ℕ} {X : Type} {r n : X → ℕ} {u : X → Word}

abbrev Input (d : ℕ → ℕ) := (n : ℕ) × Bits (d n)
abbrev sec (x : Input d) := x.1
abbrev data (x : Input d) := List.ofFn x.2
abbrev wire (x : Input d) := inputWord x.1 x.2

theorem wire_eq {k : ℕ} (h : ℕ) (v : Bits k) : inputWord h v = pack h (List.ofFn v) := by
  simp [inputWord,pack,ones,V19GateStream.unary]

theorem inputs (hd : Polynomial d) :
    Fits (@sec d) wire ∧ Computes (@sec d) wire (digits sec) ∧ Computes (@sec d) wire data := by
  have bitLength : Fits (@sec d) data := by
    apply (Poly.restrict (show Poly id d from hd) (@sec d)).mono
    exact fun x => List.length_ofFn.le
  have room := V19RoutineProofPair.bounded (self (@sec d)) bitLength
  have eq : @wire d = pair sec data := funext fun x => wire_eq ..
  rw [eq]
  exact ⟨room,V19RoutineProofPair.head room,V19RoutineProofPair.tail room⟩

abbrev Transform (d e : ℕ → ℕ) := ∀ n, Bits (d n) → Bits (e n)

def Uniform (F : Transform d e) : Prop :=
  ∀ {X : Type} {r n : X → ℕ} {u : X → Word} {y : ∀ x, Bits (d (n x))},
    Fits r u → Computes r u (digits n) → Computes r u (fun x => List.ofFn (y x)) →
    Computes r u (fun x => List.ofFn (F (n x) (y x)))

theorem packet {a : X → ℕ} {v : ∀ x, Bits (a x)}
    (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => inputWord (n x) (v x)) :=
  (V19RoutineProofPair.mk input N V).output (fun _ => (wire_eq ..).symm)

theorem project {a b : X → ℕ} {v : ∀ x, Bits (a x)} {t : ∀ x, Bits (b x)}
    (input : Fits r u) (A : Computes r u (digits b))
    (V : Computes r u (fun x => List.ofFn (V19FairTapeMachine.append (v x) (t x)))) :
    Computes r u (fun x => List.ofFn (v x)) ∧ Computes r u (fun x => List.ofFn (t x)) := by
  have K : Computes r u (digits a) := V19RoutineProofSum.numEq
    (minus input (width input V) A) (fun _ => Nat.add_sub_cancel ..)
  constructor
  · apply (take input V K).output
    intro x
    rw [append_cells,List.take_left' List.length_ofFn]
  · apply (drop input V K).output
    intro x
    rw [append_cells,List.drop_left' List.length_ofFn]

open TwoPhaseCommitment (splitTape)

theorem pieces {a b : X → ℕ} {v : ∀ x, Bits (a x + b x)}
    (input : Fits r u) (A : Computes r u (digits b))
    (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn ((splitTape (a x) (b x)) (v x)).1) ∧
    Computes r u (fun x => List.ofFn ((splitTape (a x) (b x)) (v x)).2) := by
  apply project input A
  apply V.output
  intro x
  rw [V19FairTapeMachine.append_eq,Prod.mk.eta,Equiv.symm_apply_apply]

theorem split_append {a b : ℕ} (v : Bits a) (w : Bits b) :
    splitTape a b (V19FairTapeMachine.append v w) = (v,w) := by
  rw [V19FairTapeMachine.append_eq,Equiv.apply_symm_apply]

end OwfCommit.V19PadProofInput
