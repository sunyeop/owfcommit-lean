import OwfCommit.Simulation.RoundInput.Binary
import OwfCommit.Simulation.VerifierInput.Source
import OwfCommit.Simulation.VerifierInput.Report
import OwfCommit.Arguments.PermutationIndex.Greedy

/-! Recover the transcript boundary and a fixed-width measurement from the sender’s self-delimiting fields. Only transcript sizes are decoded into unary. -/
namespace OwfCommit.ArgumentImplementationFields

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (repr encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open WordAlgorithmScan (skip past)
open PermutationIndexDivide (value value_append)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.NPRowCodec.exchanges OwfCommit.NPRowCodec.exchanges_min_length
  from OwfCommit.Arguments.Provers.RowCodec

variable {X : Type} {r n : X → ℕ} {u v w : X → Word}

theorem prefixOf (input : Fits r u) (V : Computes r u (fun x => v x ++ w x))
    (W : Computes r u w) : Computes r u v := by
  apply (take input V (minus input (len input V) (len input W))).output
  intro x
  simp

theorem natural (input : Fits r u) (V : Computes r u (fun x => encodeNat (n x) ++ w x)) :
    Computes r u (fun x => repr (n x)) ∧ Computes r u w :=
  project input (V.output (fun _ => by rw [encoded]))

theorem parameter (input : Fits r u) (V : Computes r u (fun x => GateStream.unary (n x) ++ w x)) :
    Computes r u (digits n) ∧ Computes r u w := by
  have H : Computes r u (pair n w) := V.output fun _ => VerifierInputField.unary_append ..
  exact ⟨H.seq (WordAlgorithmPair.head (fits_of_computes H input)),
    H.seq (WordAlgorithmPair.tail (fits_of_computes H input))⟩

private theorem advance (t : Transcript) (v : Word) :
    skip (OwfCommit.NPRowCodec.exchanges t ++ v) (2*t.length) = v := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    rw [OwfCommit.NPRowCodec.exchanges,List.length_cons,Nat.mul_succ]
    simp only [List.append_assoc]
    rw [past,past,ih]

theorem transcript {t : X → Transcript} (input : Fits r u)
    (V : Computes r u (fun x => encodeTranscript (t x) ++ w x)) :
    Computes r u (fun x => encodeTranscript (t x)) ∧ Computes r u w := by
  have B := fits_of_computes V input
  have cnt : Poly r (fun x => (t x).length) := B.mono (by
    intro x
    simp only [encodeTranscript,List.length_append]
    have := OwfCommit.NPRowCodec.exchanges_min_length (t x)
    omega)
  simp only [encodeTranscript,List.append_assoc] at V
  obtain ⟨K,tail⟩ := natural input V
  have J := times input (number input 2) (number_of_repr input K cnt)
  have W : Computes r u w := (scan input tail J).output (fun _ => advance ..)
  rw [show (fun x => encodeNat (t x).length ++ (OwfCommit.NPRowCodec.exchanges (t x) ++ w x)) =
      (fun x => encodeTranscript (t x) ++ w x) by simp [encodeTranscript,List.append_assoc]] at V
  exact ⟨prefixOf input V W,W⟩

theorem list_eq {α : Type} {m : ℕ} (e : α → Word) (a : Fin m → α) :
    encodeVector e a = (List.ofFn a).flatMap e := by
  induction m with
  | zero => simp [encodeVector]
  | succ m ih =>
    rw [encodeVector,List.ofFn_succ,List.flatMap_cons,ih]
    rfl

theorem pastList {l : X → List Transcript} (input : Fits r u)
    (N : Computes r u (digits fun x => (l x).length))
    (V : Computes r u (fun x => (l x).flatMap encodeTranscript ++ w x)) :
    Computes r u w := by
  let m := fun x => (l x).length
  let state := fun x j => ((l x).drop j).flatMap encodeTranscript ++ w x
  have step : Advances r m state := by
    let p := fun i : Range m => i.1
    let v := fun i : Range m => state (p i) i.2.val
    have fit : Fits (fun i : Range m => r (p i)) v := by
      apply ((fits_of_computes V input).restrict p).mono
      intro i
      have e := List.take_append_drop i.2.val (l (p i))
      have bigger := congrArg (fun t => (t.flatMap encodeTranscript).length) e
      simp only [List.flatMap_append,List.length_append] at bigger
      simp only [v,state,List.length_append]
      omega
    let t := fun i : Range m => (l (p i)).get i.2
    let tail := fun i : Range m => state (p i) (i.2.val+1)
    have act : Computes (fun i : Range m => r (p i)) v (fun i => encodeTranscript (t i) ++ tail i) := by
      apply (identity _ v).output
      intro i
      dsimp only [v,state,tail,t]
      rw [List.drop_eq_getElem_cons (show i.2.val < (l (p i)).length from i.2.isLt),
        List.flatMap_cons,List.append_assoc]
      rfl
    exact (transcript fit act).2
  exact (WordAlgorithmLoop.iterate (state := state) input V N step).output
    (fun _ => by simp [state])

theorem pastVector {a : ∀ x, Fin (n x) → Transcript} (input : Fits r u)
    (N : Computes r u (digits n))
    (V : Computes r u (fun x => encodeVector encodeTranscript (a x) ++ w x)) :
    Computes r u w := by
  apply pastList (l := fun x => List.ofFn (a x)) input
  · exact numEq N (by simp)
  · exact V.output (fun _ => by rw [list_eq])

theorem width_bound {q : ℕ} (i : Fin (2^q)) : (RoundInputCodeBinary.repr i.val).length ≤ q := by
  rw [RoundInputCodeBinary.length]
  exact Nat.clog_le_of_le_pow i.isLt

theorem pad {q : ℕ} (i : Fin (2^q)) :
    List.replicate (q-(RoundInputCodeBinary.repr i.val).length) false ++ RoundInputCodeBinary.repr i.val =
      List.ofFn ((FiniteGateSet.basis q).symm i) := by
  apply PermutationIndexGreedy.vector
  · simp only [List.length_append,List.length_replicate]
    exact Nat.sub_add_cancel (width_bound i)
  · have z : value (List.replicate (q-(RoundInputCodeBinary.repr i.val).length) false) = 0 :=
      (PermutationIndexReduce.zero_iff _).mpr (by simp)
    rw [value_append,z,RoundInputCodeBinary.exact_value, mul_zero,zero_add]
    rw [FiniteGateSet.basis,NPFastBinary.binary_eq,Equiv.apply_symm_apply]

theorem measured {i : ∀ x, Fin (2^(n x))} (input : Fits r u)
    (N : Computes r u (digits n)) (V : Computes r u (fun x => encodeNat (i x).val)) :
    Computes r u (fun x => List.ofFn ((FiniteGateSet.basis (n x)).symm (i x))) := by
  have R := (natural (n := fun x => (i x).val) (w := fun _ => []) input
    (V.output (fun _ => (List.append_nil _).symm))).1
  exact (cat input (uniformBits input (minus input N (len input R)) false) R).output (fun _ => pad _)

end OwfCommit.ArgumentImplementationFields
