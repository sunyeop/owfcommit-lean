import OwfCommit.Hashing.TargetReduction.Code
import OwfCommit.Hashing.TargetReduction.Edit

/-! Locate a call by its four public coordinates. Both the altered public key and the recovered component have uniform finite-table code. -/
namespace OwfCommit.TargetReductionRoute

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open LengthPreservingHashEndpoint (Instance)
open HonestImplementationBits (dot width)
open TargetReductionLinear (MatrixKey linear affine)
open TargetReductionProduct (Blocks Keys digest)
open TwoPhaseCommitment (splitTape)
open TargetReductionMatrix
open TargetReductionEncoding (capacity full)
open TargetReductionChain (path arg at_time)
open TargetReductionPacket (block position guesses depth column)
open TargetReductionPacket renaming number → repetitions
open TargetReductionWidths (numberCode blockCode guessCode depthCode outputCode capacityCode)
open WordAlgorithmWidth (invoke)
open TargetReductionPath (Row State path_code arg_code coordinates)
open TargetReductionPublic (base)
open TargetReductionWidths (keyCode inputCode)
open NormalizationInput (Input pieces inputs split_append)
open IndexedWireHash (Code baseQuery)
open TargetReductionPacket (publicKey keyWidth family input)
open TargetReductionPacket (Choice Public selector cases)
open TargetReductionUpdate (update)
open TargetReductionEdit (map_update)
open TargetReductionCode (key_row)
open NativeTargetHash (pack)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} (L : Instance)

theorem encode {v n : ℕ} (k : Bits (keyWidth v n)) :
    pack (fun j => pack (publicKey v n k j)) = k := by
  change (publicKey v n).symm (publicKey v n k) = k
  exact Equiv.symm_apply_apply _ _

theorem route {k : ∀ x, Bits (keyWidth (L.v (n x)) (n x))}
    {w : ∀ x, Bits (input (L.v (n x)) (n x))} {y : ∀ x, Bits (L.v (n x))}
    {c : ∀ x, Choice (L.v (n x)) (n x)}
    (h : Fits r u) (N : Num r u n) (K : BitCode r u k) (W : BitCode r u w) (Y : BitCode r u y)
    (J : Num r u (fun x => (c x).1.val)) (I : Num r u (fun x => (c x).2.1.val))
    (T : Num r u (fun x => (c x).2.2.1.val)) (P : Num r u (fun x => (c x).2.2.2.val)) :
    BitCode r u (fun x => (family (L.g (n x)) (n x)).read (c x) (k x) (w x)) ∧
    BitCode r u (fun x => (family (L.g (n x)) (n x)).edit (c x) (y x) (k x) (w x)) := by
  let v x := L.v (n x)
  let j := fun x => (c x).1
  let i := fun x => (c x).2.1
  let row := fun x => publicKey (v x) (n x) (k x) (j x)
  let word := fun x => splitTape (block (v x) (n x)) (depth (v x) (n x)) (w x)
  let u' := fun x => arg (column (L.g (n x)) (n x) (j x)) (row x) (word x) (i x)
  have D := invoke (depthCode L.program) h N
  have C := invoke (capacityCode L.program (numberCode L.program)) h N
  have B := invoke (blockCode L.program) h N
  have D' := key_row L (j := j) h N J K
  obtain ⟨left,right⟩ := pieces (a := fun x => block (v x) (n x)) (v := w) h D W
  have U := arg_code L (j := j) (i := i) (k := row) (w := word) h N J D' left right I
  have K' := read_row (M := row) (i := i) h D' I C
  obtain ⟨A,Q⟩ := coordinates (a := fun x => v x+1) (j := j) h B J
  obtain ⟨R,Z⟩ := TargetReductionEdit.run L (i := fun x => (position (v x) (n x) (j x)).1)
    (B := fun x => (position (v x) (n x) (j x)).2) (k := fun x => row x (i x)) (w := u')
    (t := fun x => (c x).2.2.1) (j := fun x => (c x).2.2.2)
    h N (invoke (numberCode L.program) h N) A Q K' U Y T P
  refine ⟨R,?_⟩
  let a := fun x => publicKey (v x) (n x) (k x)
  have H := update (M := row) (i := i) h D I D' Z
  have K₀ : BitCode r u (fun x => pack (fun b => pack (a x b))) :=
    K.output fun x => congrArg List.ofFn (encode (k x)).symm
  have E := update (M := fun x b => pack (a x b)) (i := j) h
    (invoke (guessCode L.program) h N) J K₀ H
  apply E.output
  intro x
  dsimp only
  rw [map_update (fun M => NativeTargetHash.pack M) (a x)]
  rfl

theorem decode {q : ∀ x, Fin (cases (L.v (n x)) (n x))}
    (h : Fits r u) (N : Num r u n) (Q : Num r u (fun x => (q x).val)) :
    let c := fun x => (selector (L.v (n x)) (n x)).symm (q x)
    Num r u (fun x => (c x).1.val) ∧ Num r u (fun x => (c x).2.1.val) ∧
    Num r u (fun x => (c x).2.2.1.val) ∧ Num r u (fun x => (c x).2.2.2.val) := by
  have D := invoke (depthCode L.program) h N
  have B := invoke (blockCode L.program) h N
  have V := invoke L.program h N
  obtain ⟨j,s⟩ := coordinates (j := q) (a := fun x => guesses (L.v (n x)) (n x))
    h (times h D B) Q
  obtain ⟨i,t⟩ := coordinates (a := fun x => depth (L.v (n x)) (n x))
    (j := fun x => (finProdFinEquiv.symm (q x)).2) h B s
  exact ⟨j,i,coordinates (a := fun x => repetitions (L.v (n x)) (n x))
    (j := fun x => (finProdFinEquiv.symm (finProdFinEquiv.symm (q x)).2).2) h V t⟩

end
end OwfCommit.TargetReductionRoute
