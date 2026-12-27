import OwfCommit.Circuits.Frontier.Device
import OwfCommit.Extraction.QueryReadout.Observer
import OwfCommit.Circuits.Uniform.ClockEval

/-!
# Uniform labelling of the still-coherent opening register

The public prefix is the unary security parameter followed by a framed
observer query. Exactly p basis bits follow it on every branch. In
particular the number of leading zeros of the index does not affect
input length. The conversion to the observer's self-delimiting code
takes place inside one polynomial-time transducer.
-/
namespace OwfCommit.CircuitLabel

open FrontierCircuit (Device)
open SenderMachine (Query)
open FiniteGateSet (basis)
open NPRowCodec (encodeNat)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmGrowth (self)
open WordAlgorithmJoin (digits number)
open WordAlgorithmRelease (literal)
open WordAlgorithmPair (pack pack_len)
open WordAlgorithmFrame (leading leading_pack value rest)
open VerifierInputField (after after_pack)
open GateArithmeticPacket (cat)
open UniformTuringMachine (Polynomial computes_iff)
open GraphWire (frame)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

def header (n : ℕ) (a : Message) : Message := pack n (frame a)

def raw {p : ℕ} (i : Fin (2^p)) := List.ofFn ((basis p).symm i)

def packet (n : ℕ) (a : Message) {p : ℕ} (i : Fin (2^p)) := header n a ++ raw i

theorem header_length (n : ℕ) (a : Message) :
    (header n a).length = n + 2*a.length + 2 := by
  rw [header,pack_len,GraphWire.frame_length]
  omega

theorem raw_length {p : ℕ} (i : Fin (2^p)) : (raw i).length = p := List.length_ofFn

theorem packet_length (n : ℕ) (a : Message) {p : ℕ} (i : Fin (2^p)) :
    (packet n a i).length = n + 2*a.length + 2 + p := by
  rw [packet,List.length_append,header_length,raw_length]

theorem packet_injective (n : ℕ) (a : Message) (p : ℕ) :
    Function.Injective (fun i : Fin (2^p) => packet n a i) := by
  intro i j h
  exact (basis p).symm.injective (List.ofFn_injective (List.append_cancel_left h))

def coordinate (v : Message) : Fin (2^v.length) := basis v.length v.get

theorem coordinate_raw {p : ℕ} (i : Fin (2^p)) : (coordinate (raw i)).val = i.val := by
  have val (w : Message) {k : ℕ} (b : Bits k) (e : List.ofFn b = w) :
      (coordinate w).val = (basis k b).val := by
    have len : k = w.length := by rw [← e,List.length_ofFn]
    subst k
    have same : w.get = b := List.ofFn_injective ((List.ofFn_get w).trans e.symm)
    rw [coordinate,same]
  rw [val (raw i) ((basis p).symm i) rfl,Equiv.apply_symm_apply]

theorem unpack (n : ℕ) (a : Message) {p : ℕ} (i : Fin (2^p)) :
    leading (packet n a i) = n ∧ value (after (packet n a i)) = a ∧
      rest (after (packet n a i)) = raw i := by
  have e : packet n a i = pack n (frame a ++ raw i) := by
    simp [packet,header,pack,List.append_assoc]
  rw [e,leading_pack,after_pack,WordAlgorithmScan.left,WordAlgorithmScan.right]
  exact ⟨rfl,rfl,rfl⟩

theorem separates {n m p q : ℕ} {a b : Message} {i : Fin (2^p)} {j : Fin (2^q)}
    (e : packet n a i = packet m b j) :
    n = m ∧ a = b ∧ p = q ∧ i.val = j.val := by
  obtain ⟨l,h,r⟩ := unpack n a i
  obtain ⟨l',h',r'⟩ := unpack m b j
  rw [e,l'] at l
  rw [e,h'] at h
  rw [e,r'] at r
  have width := congrArg List.length r
  have index := congrArg (fun v => (coordinate v).val) r
  simp only [raw_length] at width
  simp only [coordinate_raw] at index
  exact ⟨l.symm,h.symm,width.symm,index.symm⟩

/-- A total function, including on malformed packets. The parameter
is read from the tape and is not a separate machine input. -/
def reply (A : Device) (v : Message) :=
  A.denote.read (leading v)
    (value (after v) ++ encodeNat (coordinate (rest (after v))).val)

/-- The first bit always exists. The remaining word is the exact witness
including its trailing zeros. An empty reader response gives false and []. -/
def evaluate (A : Device) (v : Message) : Message :=
  (reply A v).headD false :: (reply A v).drop 1

theorem reply_packet (A : Device) (n : ℕ) (a : Message) {p : ℕ} (i : Fin (2^p)) :
    reply A (packet n a i) = A.denote.read n (a ++ encodeNat i.val) := by
  obtain ⟨l,h,r⟩ := unpack n a i
  rw [reply,l,h,r,coordinate_raw]

theorem evaluate_label (A : Device) (n : ℕ) (t : Transcript) (c : Message)
    {p : ℕ} (i : Fin (2^p)) :
    evaluate A (packet n (Query.label n t c).encode i) =
      (A.denote.label n t c i.val).1 :: (A.denote.label n t c i.val).2 := by
  rw [evaluate,reply_packet]
  rfl

theorem output_length (A : Device) (v : Message) :
    (evaluate A v).length ≤ A.reader.limit (leading v) + 1 := by
  have h : (reply A v).length ≤ A.reader.limit (leading v) := A.denote.bound _ _
  rw [evaluate,List.length_cons,List.length_drop]
  omega

section Uniform
variable {X : Type} {r n : X → ℕ} {u v : X → Message}

/-- This routine removes leading zeros without ever expanding a basis
index into a unary integer. -/
theorem encode_raw (h : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => encodeNat (coordinate (v x)).val) := by
  apply QueryReadout.encode_index (q := fun x => (v x).length)
    (j := fun x => coordinate (v x)) h
  apply V.output
  intro x
  rw [coordinate,Equiv.symm_apply_apply,List.ofFn_get]

theorem read_computes (A : Device) (h : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u v) : Computes r u (fun x => A.denote.read (n x) (v x)) := by
  rw [← A.network_eq]
  have tagged := cat h (literal h [true]) V
  exact WordAlgorithmSlice.take h (A.network.reader.value_computes h N tagged)
    (A.network.reader.limit_computes h N)

theorem reply_computes (A : Device) (h : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => reply A (v x)) := by
  have N := WordAlgorithmScan.prefixLen h V
  obtain ⟨prefixWord,index,_⟩ := WordAlgorithmScan.read h (VerifierInputField.suffix h V)
  exact read_computes A h N (cat h prefixWord (encode_raw h index))

theorem evaluate_computes (A : Device) (h : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => evaluate A (v x)) := by
  have z := reply_computes A h V
  exact cat h (HonestImplementationPeek.at_head h z)
    (WordAlgorithmSlice.drop h z (number h 1))

end Uniform

theorem polynomial (A : Device) : Polynomial List.length id (evaluate A) :=
  (computes_iff _).mpr (evaluate_computes A (self _) (identity _ _))

/-- One fixed Mathlib TM0 table for all transcripts, all controls and
all basis widths. Only the p raw index bits vary at fixed public input. -/
theorem exists_polynomial (A : Device) :
    ∃ f : Message → Message, Polynomial List.length id f ∧
      ∀ (n : ℕ) (t : Transcript) (c : Message) (p : ℕ) (i : Fin (2^p)),
        f (packet n (Query.label n t c).encode i) =
          (A.denote.label n t c i.val).1 :: (A.denote.label n t c i.val).2 :=
  ⟨evaluate A,polynomial A,fun n t c _ i => evaluate_label A n t c i⟩

end
end OwfCommit.CircuitLabel
