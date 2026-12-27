import OwfCommit.Protocol.HonestImplementation.Limits
import OwfCommit.Protocol.HonestImplementation.Codec
import OwfCommit.Protocol.HonestImplementation.Packet

/-! Quadratic bound on every well-formed first disclosure, including all subtrees. -/
namespace OwfCommit.HonestImplementationPayload

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmPair
open TwoPhaseCommitment InteractiveHashing HonestOpening
open GraphWire (frame encodeVector encodeVector_length)
open TreeOpeningCodec (firstEncode treeEncode unary)
open NativeHonestTree (Shape NodeSpec)
open HonestImplementationStamp (mark template expected)
open WordAlgorithmTrace (record body body_append body_cons)
open HonestImplementationPrefix (transcript_eq)
open HonestImplementationLimits (markSize)
open HonestImplementationCodec (Canonical)
open TwoPhaseCommitment.CopySetup (Header firstPart)
open NativeHonestTree (guardedWire)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def unitSize (F : Shape) := (firstEncode (template false F)).length

theorem leaf (j : ℕ) (p q : NodeSpec) :
    unitSize (.source j p q) = markSize p + 2 := by
  simp only [unitSize,template,Bool.false_eq_true,ite_false,firstEncode,List.length_cons,
    List.length_append,GraphWire.frame_length,List.length_nil,markSize]

theorem parent (j : ℕ) (p q : NodeSpec) {k : ℕ} (ch : Fin k → Shape) :
    unitSize (.parent j p q k ch) = markSize p + k + 2 + ∑ i, unitSize (ch i) := by
  simp only [unitSize,template,Bool.false_eq_true,ite_false,firstEncode,List.length_cons,
    List.length_append,encodeVector_length,id_eq,markSize,unary,List.length_replicate,List.length_nil]
  omega

theorem packet {B : ℕ} {F : Shape} {t : FirstTree} (ok : F.validFirst t = true)
    (lim : unitSize F ≤ B) : (firstEncode t).length ≤ (2*B+8)*unitSize F := by
  induction F generalizing t with
  | source j p q =>
    cases t with
    | parent => contradiction
    | leaf r y =>
      simp only [Shape.validFirst,Bool.and_eq_true,beq_iff_eq] at ok
      rw [leaf] at lim ⊢
      have A := HonestImplementationLimits.bound ok.1 (show markSize p ≤ B by omega)
      simp only [firstEncode,List.length_cons,List.length_append,GraphWire.frame_length,ok.2]
      rw [Nat.mul_add _ _ 2]
      omega
  | parent j p q k ch ih =>
    cases t with
    | leaf => contradiction
    | parent r m v =>
      by_cases e : k = m
      · subst m
        simp [Shape.validFirst] at ok
        rw [parent] at lim ⊢
        have A := HonestImplementationLimits.bound ok.1.1 (show markSize p ≤ B by omega)
        have S : (∑ i, (firstEncode (v i)).length) ≤ (2*B+8)*∑ i, unitSize (ch i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i hi
          have L : unitSize (ch i) ≤ ∑ y, unitSize (ch y) :=
            Finset.single_le_sum (f := fun y => unitSize (ch y)) (fun _ _ => Nat.zero_le _) hi
          exact ih i (ok.2 i) (by omega)
        simp only [firstEncode,List.length_cons,List.length_append,encodeVector_length,id_eq,
          unary,List.length_replicate,List.length_nil]
        rw [Nat.mul_add (2*B+8),Nat.mul_add (2*B+8),Nat.mul_add (2*B+8)]
        have K := Nat.mul_le_mul_right k (show 1 ≤ 2*B+8 by omega)
        omega
      · simp [Shape.validFirst,e] at ok

def cap (F : Shape) := (2*unitSize F+8)*unitSize F

theorem checked {H : Primitives} {n a b s d : ℕ} {S : CopySetup H n}
    {T : TreeCode H n a b s d} {F : Shape} (C : Canonical F T)
    {t : Transcript} {h : Header n S.keyWidth} {w : Word} {z : Bits (n+1) × T.First}
    (ok : S.checkedFirst T t h w = some z) : w.length ≤ n + 1 + cap F := by
  unfold CopySetup.checkedFirst at ok
  obtain ⟨⟨v,r⟩,hv,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨σ,hσ,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,hf,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i success
    simp only [Bool.and_eq_true,beq_iff_eq] at success
    have word := success.1.1.1.1.1
    have wire := success.1.1.1.1.2
    rw [C.first] at word
    rw [C.wire] at wire
    have good : F.validFirst (T.firstProof f) = true := by
      cases k : F.validFirst (T.firstProof f) with
      | true => rfl
      | false =>
        have L := congrArg List.length wire
        simp only [guardedWire,k,Bool.false_eq_true,ite_false,List.length_replicate,
          firstPart,List.length_take] at L
        omega
    have B := packet good (B := unitSize F) le_rfl
    rw [word,← (HonestImplementationPacket.split_eq hv).2,List.length_drop] at B
    unfold cap
    omega
  · contradiction

end OwfCommit.HonestImplementationPayload
