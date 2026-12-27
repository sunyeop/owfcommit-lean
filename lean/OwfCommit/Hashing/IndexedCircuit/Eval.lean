import OwfCommit.Hashing.IndexedCircuit.Rows

/-! Compute each shifted block with the original base table and concatenate in row-major order. -/
namespace OwfCommit.IndexedHashCircuitEval

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode WidthProgram)
open GateStream (unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {F : NativeTargetHash.Family} {I : Index F} (C : Code I)
    (input : Fits r u) (A : Computes r u (digits n))

include C input A in
theorem copies : Computes r u (digits fun x => F.copies (n x)) := by
  have inWidth := WordAlgorithmWidth.invoke C.inputWidth input A
  have outWidth := WordAlgorithmWidth.invoke C.outputWidth input A
  have diff := minus input inWidth outWidth
  apply (WordAlgorithmDiv.ceiling input A diff).output
  intro x
  simp [digits,NativeTargetHash.Family.copies,ShiftedTargetHash.compressionCopies]

include C input A in
theorem widths :
    Computes r u (digits fun x => I.wire.width (n x)) ∧
    Computes r u (digits fun x => F.width (n x)) ∧
    Computes r u (digits fun x => F.outputWidth (n x)) := by
  have ii := WordAlgorithmWidth.invoke C.indexWidth input A
  have b := WordAlgorithmWidth.invoke C.inputWidth input A
  have c := WordAlgorithmWidth.invoke C.outputWidth input A
  have m := copies C input A
  exact ⟨plus input ii b,times input m b,times input m c⟩

variable {key : ∀ x, Bits (I.length (n x))} {data : ∀ x, Bits (F.input (n x))}

include C input A in
theorem base (K : Computes r u (fun x => List.ofFn (key x)))
    (D : Computes r u (fun x => List.ofFn (data x))) :
    Computes r u (fun x => List.ofFn (F.hash (n x) (I.index _ (key x)) (data x))) := by
  have body := WordAlgorithmRelease.append K D input (fits_of_computes K input)
  have query : Computes r u (fun x => baseQuery (n x) (key x) (data x)) := by
    apply (WordAlgorithmPair.mk input A body).output
    intro x
    simp [pair,pack,baseQuery,unary,ones,List.append_assoc]
  exact query.seq (WordAlgorithmInvoke.computes C.base (fits_of_computes query input)
    (size input A) (fun x => C.computes (n x) (key x) (data x)))

variable {shift : ∀ x, Bits (F.input (n x))} {allData : ∀ x, Bits (F.width (n x))}

include C input A in
theorem repeated (K : Computes r u (fun x => List.ofFn (key x)))
    (S : Computes r u (fun x => List.ofFn (shift x)))
    (D : Computes r u (fun x => List.ofFn (allData x))) :
    Computes r u (fun x => F.shiftedHash (n x) (I.index _ (key x),shift x) (allData x)) := by
  let m := fun x => F.copies (n x)
  let p := fun j : Range m => j.1
  let g := fun x (i : Fin (m x)) =>
    F.hash (n x) (I.index _ (key x)) (ShiftedTargetHash.shift
      (NativeTargetHash.pack.symm (allData x) i) (shift x))
  have M := copies C input A
  apply IndexedHashCircuitRows.flatten (v := g) input M
  have room := WordAlgorithmPair.bounded (within (size input M)) (Poly.restrict input p)
  have j := WordAlgorithmPair.head room
  have orig := WordAlgorithmPair.tail room
  have N := orig.seq (A.restrict p)
  have index := orig.seq (K.restrict p)
  have data := orig.seq (D.restrict p)
  have mask := orig.seq (S.restrict p)
  have B := WordAlgorithmWidth.invoke C.inputWidth room N
  have chunk := IndexedHashCircuitRows.nth (a := fun i => m (p i)) (b := fun i => F.input (n (p i)))
    (v := fun i => allData (p i)) (i := fun i => i.2) room data j B
  have shifted := xorWords room chunk mask
  exact base C room N index shifted

end OwfCommit.IndexedHashCircuitEval
