import OwfCommit.Arguments.Implementation.Fields
import OwfCommit.Simulation.QueryCompiler.Binary
import OwfCommit.Model.SenderMachine
import OwfCommit.Protocol.HonestImplementation.Peek

/-! Serialize a fixed-width output coordinate for the observer without
expanding the coordinate index into a unary number. -/
namespace OwfCommit.QueryReadout

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmBit WordAlgorithmRelease WordAlgorithmScan
open WordAlgorithmHistory (History)
open WordAlgorithmFrame (leading)
open HonestImplementationCases (Bit)
open NPRowCodec (encodeNat encodeTranscript)
open GateArithmeticPacket (cat)
open FiniteGateSet (basis)
open SenderMachine (Program Query observer interpreter width)
open RoundInputCodeBinary (repr)
open ClassicalInteraction
open scoped Classical
open private OwfCommit.NPRowCodec.natBits from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

private theorem leading_repr (n : ℕ) :
    leading ((RoundInputCodeBinary.repr n).map Bool.not) = 0 := by
  unfold RoundInputCodeBinary.repr
  cases he : Nat.clog 2 (n+1) with
  | zero => rfl
  | succ k =>
    have h : k < Nat.clog 2 (n+1) := by rw [he]; exact Nat.lt_succ_self _
    have lt : 2^k < n+1 := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp h
    rw [OwfCommit.NPRowCodec.natBits,decide_eq_true (Nat.le_of_lt_succ lt)]
    rfl

private theorem leading_replicate (n a : ℕ) :
    leading ((List.replicate a false ++ RoundInputCodeBinary.repr n).map Bool.not) = a := by
  induction a with
  | zero => exact leading_repr n
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,List.map_cons]
    exact congrArg Nat.succ ih

private theorem trim {q : ℕ} (i : Fin (2^q)) :
    let v := List.ofFn ((basis q).symm i)
    v.drop (leading (v.map Bool.not)) = RoundInputCodeBinary.repr i.val := by
  dsimp only
  rw [← ArgumentImplementationFields.pad i,leading_replicate]
  exact List.drop_left' (by simp)

variable {X : Type} {r n q : X → ℕ} {u : X → Word}

theorem encode_index (input : Fits r u) {j : ∀ x, Fin (2^(q x))}
    (B : Computes r u (fun x => List.ofFn ((basis (q x)).symm (j x)))) :
    Computes r u (fun x => encodeNat (j x).val) := by
  have Q := HonestImplementationBits.width input B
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
  exact (wrap input word).output (fun _ => (RoundInputCodeBinary.encoded _).symm)

theorem observe (P : BitProtocol) (H : Program) (input : Fits r u) (N : Computes r u (digits n))
    {t : X → Transcript} {c : X → Word} (T : History r u t) (C : Computes r u c)
    {j : ∀ x, Fin (2^(width H (n x)))}
    (B : Computes r u (fun x => List.ofFn ((basis (width H (n x))).symm (j x)))) :
    Bit r u (fun x => (interpreter.circuit P H (n x)).bit (t x) (c x) (j x)) ∧
    Computes r u (fun x => (interpreter.circuit P H (n x)).witness (t x) (c x) (j x)) := by
  have U : Computes r u (fun x => GateStream.unary (n x)) :=
    cat input (uniformBits input N true) (literal input [false])
  have pay := cat input (cat input U (VerifierQueryBinary.transcript input T)) (wrap input C)
  have query : Computes r u (fun x => true :: ((Query.label (n x) (t x) (c x)).encode ++
      encodeNat (j x).val)) :=
    cat input (literal input [true,true,true]) (cat input pay (encode_index input B))
  have result := VerifierInputReport.observed input (observer H) query N
  exact ⟨HonestImplementationPeek.at_head input result,drop input result (number input 1)⟩

end
end OwfCommit.QueryReadout
