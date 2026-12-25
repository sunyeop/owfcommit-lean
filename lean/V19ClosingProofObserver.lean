import V19BridgeProofFields
import V19QueryProofBinary
import V19UniformSender
import V19HonestProofPeek

/-! Serialize a fixed-width output coordinate for the observer without
expanding the coordinate index into a unary number. -/
namespace OwfCommit.V19ClosingProof

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofRelease V19RoutineProofScan
open V19RoutineProofHistory (History)
open V19RoutineProofFrame (leading)
open V19HonestProofCases (Bit)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19CircuitProofPacket (cat)
open V19FiniteGateSet (basis)
open V19UniformSender (Program Query observer interpreter width)
open V19RoundProofBinary (repr)
open ClassicalInteraction
open scoped Classical
open private OwfCommit.V19NPRowCodec.natBits from V19NPRowCodec
open private OwfCommit.V19UniformSender.Query.payload from V19UniformSender
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

private theorem leading_repr (n : ℕ) :
    leading ((V19RoundProofBinary.repr n).map Bool.not) = 0 := by
  unfold V19RoundProofBinary.repr
  cases he : Nat.clog 2 (n+1) with
  | zero => rfl
  | succ k =>
    have h : k < Nat.clog 2 (n+1) := by rw [he]; exact Nat.lt_succ_self _
    have lt : 2^k < n+1 := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp h
    rw [OwfCommit.V19NPRowCodec.natBits,decide_eq_true (Nat.le_of_lt_succ lt)]
    rfl

private theorem leading_replicate (n a : ℕ) :
    leading ((List.replicate a false ++ V19RoundProofBinary.repr n).map Bool.not) = a := by
  induction a with
  | zero => exact leading_repr n
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,List.map_cons]
    exact congrArg Nat.succ ih

private theorem trim {q : ℕ} (i : Fin (2^q)) :
    let v := List.ofFn ((basis q).symm i)
    v.drop (leading (v.map Bool.not)) = V19RoundProofBinary.repr i.val := by
  dsimp only
  rw [← V19BridgeProofFields.pad i,leading_replicate]
  exact List.drop_left' (by simp)

variable {X : Type} {r n q : X → ℕ} {u : X → Word}

theorem encode_index (input : Fits r u) {j : ∀ x, Fin (2^(q x))}
    (B : Computes r u (fun x => List.ofFn ((basis (q x)).symm (j x)))) :
    Computes r u (fun x => encodeNat (j x).val) := by
  have Q := V19HonestProofBits.width input B
  have ones : Computes r u (fun x => List.ofFn (fun _ : Fin (q x) => true)) :=
    (uniformBits input Q true).output (fun _ => by rw [List.ofFn_const])
  have flip : Computes r u (fun x => (List.ofFn ((basis (q x)).symm (j x))).map Bool.not) := by
    apply (xorWords input B ones).output
    intro x
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext k
    exact Bool.xor_true _
  have word := (drop input B (prefixLen input flip)).output (fun x => trim (j x))
  exact (wrap input word).output (fun _ => (V19RoundProofBinary.encoded _).symm)

theorem observe (P : BitProtocol) (H : Program) (input : Fits r u) (N : Computes r u (digits n))
    {t : X → Transcript} {c : X → Word} (T : History r u t) (C : Computes r u c)
    {j : ∀ x, Fin (2^(width H (n x)))}
    (B : Computes r u (fun x => List.ofFn ((basis (width H (n x))).symm (j x)))) :
    Bit r u (fun x => (interpreter.circuit P H (n x)).bit (t x) (c x) (j x)) ∧
    Computes r u (fun x => (interpreter.circuit P H (n x)).witness (t x) (c x) (j x)) := by
  have U : Computes r u (fun x => V19GateStream.unary (n x)) :=
    cat input (uniformBits input N true) (literal input [false])
  have pay := cat input (cat input U (V19QueryProofBinary.transcript input T)) (wrap input C)
  have query : Computes r u (fun x => true :: ((Query.label (n x) (t x) (c x)).encode ++
      encodeNat (j x).val)) :=
    cat input (literal input [true,true,true]) (cat input pay (encode_index input B))
  have result := V19DecodeProofReport.observed input (observer H) query N
  exact ⟨V19HonestProofPeek.at_head input result,drop input result (number input 1)⟩

end
end OwfCommit.V19ClosingProof
