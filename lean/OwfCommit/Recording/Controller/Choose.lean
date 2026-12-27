import OwfCommit.Recording.Controller.Codec
import OwfCommit.Recording.Controller.Erase
import OwfCommit.Protocol.HonestImplementation.Peek
import OwfCommit.Hashing.IndexedCircuit.Valid

/-! Uniform lookup of the private branch decision. Missing replies, keys of
the wrong size and unused entries never count as matching digests. -/
namespace OwfCommit.RecorderControllerChoose

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit RecorderControllerCodec
open GateArithmeticTable (room lift index source extended)
open TargetReductionMatrix (Num)
open PublicHashKey IndexedWireHash InteractiveHashing
open WordAlgorithmPredicate (natLt Checks)
open WordAlgorithmHistory (History sizeOfTrace)
open HonestImplementationPeek (get get_some)
open PreKeyRecorder (visibleKey)
open RecorderControllerErase (data projected)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} (f : FunctionFamily d)
local notation "S" => ProtocolGrid.schedule I.wire f

private theorem retag {n a b : ℕ} (h : a = b) (v : Word) (g : Bits b → Index.Keys F n) :
    (decodeBits a v).map (fun z => g (Equiv.cast (congrArg Bits h) z)) =
    (decodeBits b v).map g := by
  subst b
  rfl

def miss (I : Index F) (m : ℕ) (key digest : Word) (z : Option (Bits (F.width m))) : Bool :=
  !(z.isSome && decide (I.wire.target m key ((List.ofFn (cell z)).drop 1) = digest))

private theorem miss_spec (m : ℕ) (key digest : Word) {a : Bits (I.wire.width m)}
    (ha : decodeBits (I.wire.width m) key = some a) (z : Option (Bits (F.width m))) :
    miss I m key digest z = true ↔
      ¬ ∃ w, z = some w ∧ F.targetHashGame.hash m (I.wire.read m a) w = digest := by
  cases z with
  | none => simp [miss]
  | some w =>
    have eq : (List.ofFn (cell (some w))).drop 1 = List.ofFn w := by
      simp [cell,List.ofFn_succ]
    rw [miss,eq]
    simp [ProtocolGrid.KeyWire.target,ha,NativeTargetHash.Family.targetHashGame]

theorem formula {m slots : ℕ} (i : Fin ((S).copies.count m)) (t : Transcript) (digest : Message)
    (L : Table ((S).copies.count m) slots (F.width m)) :
    let j := PreKeyExecution.boundary S m i
    let key := (get t j).2
    PreKeyRecorder.choose I f m i t digest L =
      if j < t.length ∧ (decodeBits (I.wire.width m) key).isSome = true then
        (List.ofFn (fun l => miss I m key digest (L i l))).all id
      else true := by
  intro j key
  unfold PreKeyRecorder.choose visibleKey
  by_cases h : j < t.length
  · rw [get_some t j h,Option.bind_some,retag (ProtocolGrid.keyWidth I.wire f m)]
    change (!(decodeBits (I.wire.width m) key |>.map (I.wire.read m) |>.any _)) = _
    cases hk : decodeBits (I.wire.width m) key with
    | none => simp
    | some a =>
      rw [ite_eq_left ⟨h,rfl⟩]
      apply Bool.eq_iff_iff.mpr
      simp [Option.any,List.all_eq_true,List.mem_ofFn,miss_spec m key digest hk]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp [h]

variable {X : Type} {r n slots : X → ℕ} {u digest key : X → Word}
  (C : Code I)

include C in
theorem reject {z : ∀ x, Option (Bits (F.width (n x)))}
    (input : Fits r u) (N : Num r u n) (K : Computes r u key) (H : Computes r u digest)
    (Z : Computes r u (fun x => List.ofFn (cell (z x)))) :
    Computes r u (fun x => [miss I (n x) (key x) (digest x) (z x)]) := by
  have head : Checks r u (fun x => (z x).isSome = true) := by
    apply (WordAlgorithmArray.front input Z).output
    intro x
    cases hx : z x <;> simp [cell,List.ofFn_succ,WordAlgorithmArray.first,hx]
  have hash := IndexedHashCircuitValid.evaluate C input N K (drop input Z (number input 1))
  have eq := WordAlgorithmEqual.words input hash H
  apply (WordAlgorithmPredicate.not input (WordAlgorithmPredicate.and input head eq)).output
  intro x
  simp [miss]

include C in
theorem choose {i : ∀ x, Fin ((S).copies.count (n x))} {t : X → Transcript}
    {L : ∀ x, Table ((S).copies.count (n x)) (slots x) (F.width (n x))}
    (input : Fits r u) (N : Num r u n) (W : Num r u slots)
    (J : Num r u (fun x => (i x).val))
    (B : Num r u (fun x => PreKeyExecution.boundary S (n x) (i x)))
    (T : History r u t) (H : Computes r u digest) (E : Computes r u (fun x => encode (L x))) :
    Computes r u (fun x => [PreKeyRecorder.choose I f (n x) (i x) (t x) (digest x) (L x)]) := by
  let j := fun x => PreKeyExecution.boundary S (n x) (i x)
  let raw := fun x => (get (t x) (j x)).2
  obtain ⟨keyWidth,wordWidth,_⟩ := IndexedHashCircuitEval.widths C input N
  have keyCode : Computes r u raw := (HonestImplementationPeek.read input T B).2
  have seen := natLt input B (sizeOfTrace input T)
  have valid : Checks r u (fun x => (decodeBits (I.wire.width (n x)) (raw x)).isSome = true) := by
    apply (HonestImplementationPeek.test input keyWidth keyCode).output
    intro x
    simp
  have ok := WordAlgorithmPredicate.and input seen valid
  have room' := room input W
  let p := fun a : Range slots => a.1
  have move {v : X → Word} (V : Computes r u v) :
      Computes (source slots r) (extended slots u) (fun a => v (p a)) :=
    (WordAlgorithmPair.tail room').seq (V.restrict p)
  have saved := RecorderControllerCodec.read (t := fun a => L (p a))
    (i := fun a => i (p a)) (j := fun a => a.2)
    room' (lift input W W) (lift input W wordWidth) (move E) (lift input W J) (index input W)
  have checked := reject C (z := fun a => L (p a) (i (p a)) a.2) room' (lift input W N)
    (move keyCode) (move H) saved
  have all := WordAlgorithmGather.every input W
    (b := fun x l => miss I (n x) (raw x) (digest x) (L x (i x) l)) checked
  apply (WordAlgorithmPredicate.iteWord input ok all (literal input [true])).output
  intro x
  rw [formula f (I := I)]
  dsimp only [raw,j]
  split <;> rfl

theorem initial {normal : ∀ x, (S).normal (n x) = true} {sign : X → Bool}
    (Q : ∀ x, PublicModel.Recorder I f (n x) (normal x) (sign x))
    (c : ∀ x, Fin ((S).componentsPred (n x)+1))
    (input : Fits r u) (copies : Num r u (fun x => (S).copies.count (n x)))
    (W : Num r u (fun x => (Q x).W)) (B : Num r u (fun x => F.width (n x))) :
    Computes r u (fun x => encode (projected (Q x) (c x) (data (Q x) (c x)).initial)) :=
  RecorderControllerCodec.initial input copies W B

end
end OwfCommit.RecorderControllerChoose
