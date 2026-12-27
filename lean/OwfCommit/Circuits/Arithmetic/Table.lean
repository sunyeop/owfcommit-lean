import OwfCommit.Circuits.Arithmetic.Packet

/-! A dynamic table of gate words. The inverse traverses the indices in reverse order and inverts each word. -/
namespace OwfCommit.GateArithmeticTable

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FiniteGateSet RewindCompilerBits
open GateStream (unary)
open GateArithmeticPacket
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a : X → ℕ} {u : X → Word}

abbrev extended (n : X → ℕ) (u : X → Word) (i : Range n) := pack i.2.val (u i.1)

abbrev source (n : X → ℕ) (r : X → ℕ) (i : Range n) := r i.1

theorem room (input : Fits r u) (count : Computes r u (digits n)) :
    Fits (source n r) (extended n u) :=
  WordAlgorithmPair.bounded (within (size input count)) (Poly.restrict input (fun i : Range n => i.1))

theorem index (input : Fits r u) (count : Computes r u (digits n)) :
    Computes (source n r) (extended n u) (digits fun i => i.2.val) :=
  WordAlgorithmPair.head (room input count)

theorem lift (input : Fits r u) (count : Computes r u (digits n)) (A : Computes r u (digits a)) :
    Computes (source n r) (extended n u) (digits fun i => a i.1) :=
  (WordAlgorithmPair.tail (room input count)).seq (A.restrict (fun i : Range n => i.1))

def rev (i : Range n) : Range n := ⟨i.1,i.2.rev⟩

theorem backward (input : Fits r u) (count : Computes r u (digits n)) :
    Computes (source n r) (extended n u) (fun i => extended n u (rev i)) := by
  have p := room input count
  have j := minus p (lift input count count) (plus p (index input count) (number p 1))
  exact WordAlgorithmPair.mk p j (WordAlgorithmPair.tail p)

def Each (r : X → ℕ) (u : X → Word) (n : X → ℕ)
    (f : ∀ x, Fin (n x) → List Raw) : Prop :=
  Renders (source n r) (extended n u) (fun i => f i.1 i.2)

theorem loop (input : Fits r u) (count : Computes r u (digits n))
    {f : ∀ x, Fin (n x) → List Raw} (body : Each r u n f) :
    Renders r u (fun x => (List.finRange (n x)).flatMap (f x)) := by
  unfold Each at body
  intro inv
  cases inv with
  | false =>
    have A : Given r u n (fun x j => traceBits false (f x j)) := body false
    apply (table input count A).output
    intro x
    simp [traceBits,oriented,List.flatMap_assoc]
  | true =>
    have A : Given r u n (fun x j => traceBits true (f x j.rev)) :=
      (backward input count).seq ((body true).restrict rev)
    apply (table input count A).output
    intro x
    simp [traceBits,oriented,List.reverse_flatMap,List.finRange_reverse,List.flatMap_map,List.flatMap_assoc]

end OwfCommit.GateArithmeticTable
