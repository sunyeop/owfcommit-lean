import OwfCommit.Protocol.HonestImplementation.Guard

/-! Bound triangular packet lengths and encoded node records by the public shape data. -/
namespace OwfCommit.HonestImplementationLimits

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmPair
open TwoPhaseCommitment InteractiveHashing HonestOpening
open GraphWire (frame encodeVector encodeVector_length)
open TreeOpeningCodec (firstEncode treeEncode unary)
open NativeHonestTree (Shape NodeSpec)
open HonestImplementationStamp (mark template expected)
open WordAlgorithmTrace (record body body_append body_cons)
open HonestImplementationPrefix (transcript_eq)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NativeHonestTree.encodeRow_of_decode from OwfCommit.Trees.NativeHonestTree

theorem row {m pos : ℕ} {w : Word} (h : (decodeRow m pos w).isSome = true) :
    w.length = pos + m + 1 := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
  rw [← OwfCommit.NativeHonestTree.encodeRow_of_decode hv]
  simp [encodeRow]
  omega

theorem payload {m k pos : ℕ} {t : Transcript} {v : PublicTranscript m k}
    (h : decodeFrom m k pos t = some v) :
    (body t).length ≤ m*(2*(pos+k+m)+4) := by
  induction m generalizing pos t with
  | zero =>
    cases t with
    | nil => simp [WordAlgorithmTrace.body_nil]
    | cons => contradiction
  | succ m ih =>
    rcases t with _|⟨⟨(_|⟨b,(_|⟨a,r⟩)⟩),w⟩,l⟩ <;> try contradiction
    rw [decodeFrom] at h
    obtain ⟨_,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,e,_⟩ := Option.bind_eq_some_iff.mp h
    have W := row (Option.isSome_iff_exists.mpr ⟨_,hw⟩)
    have E := ih e
    rw [show pos+1+k+m = pos+k+(m+1) by omega] at E
    simp only [body_cons,List.length_append,GraphWire.frame_length,List.length_cons,List.length_nil]
    rw [Nat.succ_mul m]
    omega

def markSize (N : NodeSpec) := (TreeOpeningCodec.record (expected N)).length

theorem size_eq (N : NodeSpec) :
    markSize N = N.inputWidth + 2*(N.hashWidth+N.outputWidth+N.seedWidth+N.challenges)+14 := by
  simp only [markSize,expected,mark,TreeOpeningCodec.record,transcript_eq,record,pack_len,
    List.length_append,GraphWire.frame_length,unary,List.length_replicate,List.length_cons,
    List.length_nil,WordAlgorithmTrace.body_nil]
  omega

theorem bound {N : NodeSpec} {p : NodeRecord} {B : ℕ} (ok : N.validRecord p = true)
    (h : markSize N ≤ B) :
    (TreeOpeningCodec.record p).length + 2*N.inputWidth ≤ (2*B+8)*markSize N := by
  obtain ⟨hh,ho,hs,v,hv⟩ := N.checked_record_fields p ok
  have E := payload hv
  have L := HonestImplementationStamp.length_of_decode hv
  have M := size_eq N
  have A := Nat.mul_le_mul (show N.challenges ≤ markSize N by omega)
    (show 2*(0+N.outputWidth+N.challenges)+4 ≤ 2*B+4 by omega)
  rw [Nat.mul_comm (markSize N)] at A
  rw [show (2*B+8)*markSize N = (2*B+4)*markSize N + 4*markSize N by ring]
  simp only [TreeOpeningCodec.record,transcript_eq,record,pack_len,List.length_append,
    GraphWire.frame_length,unary,List.length_replicate,List.length_cons,List.length_nil]
  omega

end OwfCommit.HonestImplementationLimits
