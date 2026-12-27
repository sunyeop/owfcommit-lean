import OwfCommit.Circuits.GateLists.LabelBase
import OwfCommit.Circuits.Interactions.InteractionCostPorts
import OwfCommit.Circuits.Simulation.Meter
import OwfCommit.Simulation.Coherent.Shape

/-!
# Public bounds for coherent requests

The reader can inspect only a prefix of its request. Clip the public
query to that limit, and use leading zero bits in the index field to
compensate for shorter frames. The actual index still occupies exactly
the last p wires. The bounded form works even for arbitrarily long
off-path transcripts, with a width depending only on n and p.
-/
namespace OwfCommit.CircuitLabel

open FrontierCircuit (Device)
open CircuitModel (Network)
open FiniteGateSet (basis)
open SenderMachine (Query)
open WordAlgorithmPair (pack)
open WordAlgorithmFrame (leading_pack)
open VerifierInputField (after_pack)
open WordAlgorithmGrowth (Poly self const)
open UniformTuringMachine (Polynomial)
open GraphWire (frame)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option maxRecDepth 2400

theorem coordinate_padded (k : ℕ) {p : ℕ} (i : Fin (2^p)) :
    (coordinate (List.replicate k false ++ raw i)).val = i.val := by
  have val (w : Message) {j : ℕ} (b : Bits j) (e : List.ofFn b = w) :
      (coordinate w).val = (basis j b).val := by
    have len : j = w.length := by rw [← e,List.length_ofFn]
    subst j
    have same : w.get = b := List.ofFn_injective ((List.ofFn_get w).trans e.symm)
    rw [coordinate,same]
  let z : Bits k := fun _ => false
  have e : List.ofFn (Fin.append z ((basis p).symm i)) = List.replicate k false ++ raw i := by
    rw [List.ofFn_fin_append]
    simp only [z,List.ofFn_const,raw]
  rw [val _ _ e,CanonicalFlagCoordinates.basis_append_val,Equiv.apply_symm_apply,
    show basis k z = 0 from CircuitBorn.zero_index k]
  simp

theorem reply_padded (A : Device) (n k : ℕ) (a : Message) {p : ℕ} (i : Fin (2^p)) :
    reply A (header n a ++ List.replicate k false ++ raw i) =
      A.denote.read n (a ++ NPRowCodec.encodeNat i.val) := by
  have e : header n a ++ List.replicate k false ++ raw i =
      pack n (frame a ++ (List.replicate k false ++ raw i)) := by
    simp [header,pack,List.append_assoc]
  rw [reply,e,leading_pack,after_pack,WordAlgorithmScan.left,WordAlgorithmScan.right,
    coordinate_padded]

variable (A : Device)

/-- Clipping the query before the observer appends its variable-length
outcome code has no effect, even at a zero input limit. -/
theorem read_clip (n : ℕ) (w u : Message) :
    A.denote.read n (w.take (A.reader.limit n) ++ u) = A.denote.read n (w ++ u) := by
  obtain ⟨B,rfl⟩ := A.represented
  rw [Device.realize]
  change B.denote.read n (w.take (B.reader.limit n) ++ u) = _
  by_cases e : w.length ≤ B.reader.limit n
  · rw [List.take_of_length_le e]
  have a : B.reader.limit n ≤ w.length := by omega
  have b : B.reader.limit n ≤ (w.take (B.reader.limit n)).length := by
    rw [List.length_take]
    exact le_min le_rfl a
  rw [← B.read_take n (_ ++ u),← B.read_take n (w ++ u),
    List.take_append_of_le_length b,List.take_append_of_le_length a,List.take_take,min_self]

theorem limits : Poly id A.reader.limit ∧ Poly id A.gates.limit := by
  obtain ⟨B,rfl⟩ := A.represented
  exact ⟨B.reader.limit_poly,B.gates.limit_poly⟩

def memoryBits (n : ℕ) := (A.denote.source n).bits

theorem memory_le (n : ℕ) : memoryBits A n ≤ A.gates.limit n := by
  obtain ⟨B,rfl⟩ := A.represented
  rw [memoryBits,Device.realize]
  exact (Nat.le_add_right _ _).trans (CircuitInteractionCost.source_width B n)

def clipped (n : ℕ) (t : Transcript) (c : Message) :=
  (Query.label n t c).encode.take (A.reader.limit n)

def publicWord (n : ℕ) (t : Transcript) (c : Message) :=
  let a := clipped A n t c
  header n a ++ List.replicate (2*(A.reader.limit n - a.length)) false

def offset (n : ℕ) := n + 2*A.reader.limit n + 2

def width (n p : ℕ) := offset A n + p

theorem public_length (n : ℕ) (t : Transcript) (c : Message) :
    (publicWord A n t c).length = offset A n := by
  have le : (clipped A n t c).length ≤ A.reader.limit n := List.length_take_le _ _
  simp only [publicWord,offset,List.length_append,header_length,List.length_replicate]
  omega

def publicBits (n : ℕ) (t : Transcript) (c : Message) : Bits (offset A n) :=
  CoherentSimulationShape.bits _ (publicWord A n t c)

def wires (n : ℕ) (t : Transcript) (c : Message) {p : ℕ} (i : Fin (2^p)) :
    Bits (width A n p) := Fin.append (publicBits A n t c) ((basis p).symm i)

theorem wires_list (n : ℕ) (t : Transcript) (c : Message) {p : ℕ} (i : Fin (2^p)) :
    List.ofFn (wires A n t c i) = publicWord A n t c ++ raw i := by
  rw [wires,List.ofFn_fin_append,publicBits,CoherentSimulationShape.of_bits (public_length A n t c)]
  rfl

theorem wires_injective (n : ℕ) (t : Transcript) (c : Message) (p : ℕ) :
    Function.Injective (fun i : Fin (2^p) => wires A n t c i) := by
  intro i j e
  have same := congrArg List.ofFn e
  rw [wires_list,wires_list] at same
  exact (basis p).symm.injective (List.ofFn_injective (List.append_cancel_left same))

theorem evaluate_wires (n : ℕ) (t : Transcript) (c : Message) {p : ℕ} (i : Fin (2^p)) :
    evaluate A (List.ofFn (wires A n t c i)) =
      (A.denote.label n t c i.val).1 :: (A.denote.label n t c i.val).2 := by
  rw [wires_list,evaluate,publicWord,reply_padded,clipped,read_clip]
  rfl

def extent (n : ℕ) := width A n (memoryBits A n)

theorem offset_poly : Poly id (offset A) :=
  ((self id).add ((const id 2).mul (limits A).1)).add (const id 2)

theorem extent_poly : Poly id (extent A) :=
  (offset_poly A).add ((limits A).2.mono (memory_le A))

structure Request where
  n : ℕ
  transcript : Transcript
  control : Message
  index : Fin (2^memoryBits A n)

def argument (x : Request A) := List.ofFn (wires A x.n x.transcript x.control x.index)

def answer (x : Request A) : Message :=
  (A.denote.sender x.n).bit x.transcript x.control x.index ::
    (A.denote.sender x.n).witness x.transcript x.control x.index

theorem argument_length (x : Request A) : (argument A x).length = extent A x.n :=
  List.length_ofFn

theorem actual (x : Request A) : evaluate A (argument A x) = answer A x :=
  evaluate_wires A x.n x.transcript x.control x.index

/-- On the sender's actual opening width, one table has a worst-case
polynomial bound in n even when the original transcript is unbounded.
The input convention supplies the bounded public prefix and raw index. -/
theorem public_time : Polynomial (fun x : Request A => x.n) (argument A) (answer A) := by
  obtain ⟨Λ,I,M,finite,c,k,run⟩ := polynomial A
  obtain ⟨a,b,bound⟩ := (const id c).mul (((extent_poly A).add (const id 1)).pow k)
  refine ⟨Λ,I,M,finite,a,b,fun x => ?_⟩
  have ready := run (argument A x)
  rw [actual,argument_length] at ready
  exact ready.more (bound x.n)

end
end OwfCommit.CircuitLabel
