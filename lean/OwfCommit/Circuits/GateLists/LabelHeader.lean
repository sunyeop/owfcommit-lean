import OwfCommit.Circuits.GateLists.LabelBounds

/-!
# Forming the public field before the coherent label query

The classical transducer takes unary n followed by a copy of the
available query prefix. It does not take a basis index. When supplied
the bounded prefix, preparing the field costs polynomial time in n.
Supplying a longer prefix has the same output.
-/
namespace OwfCommit.CircuitLabel

open FrontierCircuit (Device)
open SenderMachine (Query)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (self const)
open WordAlgorithmPair (pack pack_len)
open WordAlgorithmJoin (digits number)
open WordAlgorithmFrame (leading leading_pack)
open VerifierInputField (after after_pack)
open UniformTuringMachine (Polynomial computes_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable (A : Device)

def prepare (v : Message) : Message :=
  let n := leading v
  let a := (after v).take (A.reader.limit n)
  header n a ++ List.replicate (2*(A.reader.limit n - a.length)) false

theorem prepare_full (n : ℕ) (t : Transcript) (c : Message) :
    prepare A (pack n (Query.label n t c).encode) = publicWord A n t c := by
  rw [prepare,leading_pack,after_pack]
  rfl

theorem prepare_clipped (n : ℕ) (t : Transcript) (c : Message) :
    prepare A (pack n (clipped A n t c)) = publicWord A n t c := by
  rw [prepare,leading_pack,after_pack,clipped,List.take_take,min_self]
  rfl

variable {X : Type} {r n : X → ℕ} {u v : X → Message}

theorem limit_computes (h : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => A.reader.limit (n x)) := by
  obtain ⟨B,rfl⟩ := A.represented
  exact B.reader.limit_computes h N

theorem prepare_computes (h : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => prepare A (v x)) := by
  have N := WordAlgorithmScan.prefixLen h V
  have L := limit_computes A h N
  have W := WordAlgorithmSlice.take h (VerifierInputField.suffix h V) L
  have H := WordAlgorithmPair.mk h N (WordAlgorithmScan.wrap h W)
  have extra := WordAlgorithmSub.minus h L (HonestImplementationBits.len h W)
  have count := WordAlgorithmMul.times h (number h 2) extra
  exact GateArithmeticPacket.cat h H (WordAlgorithmBit.uniformBits h count false)

theorem prepare_polynomial : Polynomial List.length id (prepare A) :=
  (computes_iff _).mpr (prepare_computes A (self _) (identity _ _))

structure Public where
  n : ℕ
  transcript : Transcript
  control : Message

def available (x : Public) := pack x.n (clipped A x.n x.transcript x.control)

theorem available_length (x : Public) :
    (available A x).length ≤ x.n + (A.reader.limit x.n + 1) := by
  rw [available,pack_len]
  exact Nat.add_le_add_left (Nat.add_le_add_right (List.length_take_le _ _) _) _

theorem prepare_time : Polynomial Public.n (available A)
    (fun x => publicWord A x.n x.transcript x.control) := by
  obtain ⟨Λ,I,M,finite,c,k,run⟩ := prepare_polynomial A
  have bound := (self id).add ((limits A).1.add (const id 1))
  obtain ⟨a,b,poly⟩ := (const id c).mul ((bound.add (const id 1)).pow k)
  refine ⟨Λ,I,M,finite,a,b,fun x => ?_⟩
  have ready := run (available A x)
  rw [show prepare A (available A x) = _ from prepare_clipped A x.n x.transcript x.control] at ready
  apply ready.more
  exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
    (Nat.add_le_add_right (available_length A x) 1) k)).trans (poly x.n)

end
end OwfCommit.CircuitLabel
