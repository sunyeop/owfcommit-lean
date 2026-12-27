import OwfCommit.Circuits.Transcript.Query
import OwfCommit.Machines.WordAlgorithms.Array

/-!
# Register extension on arbitrary encoded dimensions

A positive binary dimension gains exactly b low-order zeros. For zero
the canonical representation remains empty. Truncation therefore recovers
the original query on every input, including dimensions that fail the
power-of-two check. This statement concerns the query representation.
-/
namespace OwfCommit.TranscriptCircuit

open AdaptiveVerifierQuery (Query)
open CircuitRoundSize (query_input query_qubits)
open ArgumentImplementationFields (natural)
open RoundInputCodeBinary (encoded)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmSub (minus)
open WordAlgorithmScan (wrap)
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open NPRowCodec (encodeNat)

open private OwfCommit.NPRowCodec.natBits from OwfCommit.Arguments.Provers.RowCodec
local notation "binaryWord" => RoundInputCodeBinary.repr
local notation "bitsOf" => OwfCommit.NPRowCodec.natBits

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

private theorem log_shift {d : ℕ} (b k : ℕ) (pos : 0 < d) (hk : k ≤ 1) :
    Nat.clog 2 (d * 2^b + k) = Nat.clog 2 (d+k) + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hp : 0 < d * 2^b := Nat.mul_pos pos (by positivity)
    rw [pow_succ,← Nat.mul_assoc,Nat.clog_of_one_lt Nat.one_lt_two
      (show 1 < d * 2^b * 2 + k by omega)]
    rw [show (d * 2^b * 2 + k + 2 - 1) / 2 = d * 2^b + k by omega,ih,Nat.add_assoc]

theorem enlarge_qubits_pos (b : ℕ) (q : Query) (h : 0 < q.round.d) :
    Nat.clog 2 (enlarge b q).round.d = Nat.clog 2 q.round.d + b :=
  log_shift b 0 h (by decide)

theorem enlarge_power_iff (b : ℕ) (q : Query) :
    2^Nat.clog 2 (enlarge b q).round.d = (enlarge b q).round.d ↔
      2^Nat.clog 2 q.round.d = q.round.d := by
  refine ⟨?_,enlarge_power b q⟩
  by_cases h : q.round.d = 0
  · simp [enlarge,h]
  · intro e
    rw [enlarge_qubits_pos b q (Nat.pos_of_ne_zero h),pow_add] at e
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^b) e

theorem enlarge_length_pos (b : ℕ) (q : Query) (h : 0 < q.round.d) :
    (enlarge b q).encode.length = q.encode.length + 4*b := by
  simp only [Query.encode,List.length_append,GraphWire.frame_length,RoundInput.input_length,
    enlarge,log_shift b 1 h le_rfl]
  omega

private theorem zero_bits (b : ℕ) : bitsOf b 0 = List.replicate b false := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp [OwfCommit.NPRowCodec.natBits,List.replicate_succ,ih]

private theorem shift_bits (b k d : ℕ) (fit : d < 2^k) :
    bitsOf (k+b) (d * 2^b) = bitsOf k d ++ List.replicate b false := by
  induction k generalizing d with
  | zero =>
    have e : d = 0 := by simpa using fit
    simp [e,zero_bits]
  | succ k ih =>
    have le : 2^k * 2^b ≤ d * 2^b ↔ 2^k ≤ d :=
      ⟨fun h => Nat.le_of_mul_le_mul_right h (by positivity),Nat.mul_le_mul_right _⟩
    rw [Nat.succ_add,OwfCommit.NPRowCodec.natBits,OwfCommit.NPRowCodec.natBits,
      pow_add,Nat.mul_mod_mul_right,ih _ (Nat.mod_lt _ (by positivity))]
    simp only [le,List.cons_append]

theorem repr_shift (b d : ℕ) (h : 0 < d) :
    binaryWord (d * 2^b) = binaryWord d ++ List.replicate b false := by
  unfold RoundInputCodeBinary.repr
  rw [log_shift b 1 h le_rfl]
  exact shift_bits _ _ _ ((Nat.lt_succ_self _).trans_le (Nat.le_pow_clog Nat.one_lt_two _))

theorem repr_restore (b d : ℕ) :
    (binaryWord (d * 2^b)).take ((binaryWord (d * 2^b)).length - b) = binaryWord d := by
  by_cases h : d = 0
  · subst d
    rw [Nat.zero_mul,show binaryWord 0 = [] from rfl]
    simp
  · rw [repr_shift b d (Nat.pos_of_ne_zero h)]
    simp

variable {X : Type} {r b : X → ℕ} {u tail : X → Message} {Q : X → Query}

theorem query_dimension_repr (F : Fits r u)
    (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (fun x => binaryWord (Q x).round.d) := by
  have A := query_input F Z
  simp only [RoundInput.input] at A
  exact (natural F (natural F (natural F A).2).2).1

theorem restore_dimension_repr (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b)) :
    Computes r u (fun x => binaryWord (Q x).round.d) := by
  have D := query_dimension_repr F Z
  exact (WordAlgorithmSlice.take F D (minus F (len F D) B)).output
    (fun x => repr_restore (b x) (Q x).round.d)

theorem restore_qubits_general (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b)) :
    Computes r u (digits fun x => Nat.clog 2 (Q x).round.d) :=
  RoundInputCodeDimension.precision F (restore_dimension_repr F Z B)

theorem restore_dimension_general (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b)) :
    Computes r u (fun x => encodeNat (Q x).round.d) :=
  (wrap F (restore_dimension_repr F Z B)).output (fun _ => (encoded _).symm)

theorem restore_query_general (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b)) :
    Computes r u (fun x => (Q x).encode ++ tail x) :=
  replace_dimension (Q := fun x => enlarge (b x) (Q x))
    (d := fun x => (Q x).round.d) F Z (restore_dimension_general F Z B)

theorem enlarge_query_general (F : Fits r u)
    (Z : Computes r u (fun x => (Q x).encode ++ tail x))
    (B : Computes r u (digits b)) :
    Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x) := by
  have D := query_dimension_repr F Z
  have W := WordAlgorithmArray.test F D D (cat F D (WordAlgorithmBit.uniformBits F B false))
  have G : Computes r u (fun x => encodeNat ((Q x).round.d * 2^b x)) := by
    apply (wrap F W).output
    intro x
    rw [encoded]
    by_cases h : (Q x).round.d = 0
    · rw [h,Nat.zero_mul,show binaryWord 0 = [] from rfl,ite_eq_left rfl]
    · have ne : binaryWord (Q x).round.d ≠ [] := by
        intro e
        have v := RoundInputCodeBinary.exact_value (Q x).round.d
        rw [e,PermutationIndexDivide.value_empty] at v
        exact h v.symm
      rw [ite_eq_right ne,repr_shift _ _ (Nat.pos_of_ne_zero h)]
  exact replace_dimension F Z G

theorem enlarge_query_iff_general (F : Fits r u) (B : Computes r u (digits b)) :
    Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x) ↔
      Computes r u (fun x => (Q x).encode ++ tail x) :=
  ⟨fun Z => restore_query_general F Z B,fun Z => enlarge_query_general F Z B⟩

end OwfCommit.TranscriptCircuit
