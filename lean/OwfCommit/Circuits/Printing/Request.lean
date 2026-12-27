import OwfCommit.Circuits.Printing.GraphTable
import OwfCommit.Circuits.Transcript.Allocation
import OwfCommit.Arguments.Initialization.Row

/-!
# The original classical request

It contains the unary security parameter, the binary private dimension
and the original classical statement. In particular the generator does
not receive a precomputed adjacency table or the size of the event bank.
-/
namespace OwfCommit.PrintedCircuit

open ArgumentReduction
open UniformDirectedCompiler (Compiler)
open NPRowCodec (encodeNat)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmPair (pair pack pack_len head tail mk)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmPredicate (Checks)
open TranscriptCircuit (allocationSize allocationQubits allocationBank_eq
  bankWidth bankWidth_computes extent)
open GateArithmeticPacket (cat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000

/--
The public input to transcript simulation consists of the security
parameter, the statement and the private dimension. Its encoding requires
neither a witness nor a precomputed graph.
-/
structure Request where
  n : ℕ
  x : Message
  d : ℕ

namespace Request

def input := pair n (fun b => encodeNat b.d ++ b.x)
abbrev bytes (b : Request) := (input b).length
def size (b : Request) := b.n+b.x.length+Nat.clog 2 b.d
abbrev Generates := Computes bytes input

theorem budget : Fits size input := by
  refine ⟨4,1,fun b => ?_⟩
  have h := PrivateDimension.dimension_length b.d
  simp only [input,pair,pack_len,List.length_append,size,pow_one]
  omega

theorem room : Fits bytes input := self _

theorem parameter : Generates (digits n) := head room

theorem decoded : Generates x ∧
    Generates (digits fun b => Nat.clog 2 b.d) ∧
    Checks bytes input (fun b => 2^Nat.clog 2 b.d = b.d) := by
  have S : Generates (fun b => encodeNat b.d ++ b.x) := tail room
  obtain ⟨D,X⟩ := ArgumentImplementationFields.natural (n := d) (w := x) room S
  exact ⟨X,RoundInputCodeDimension.precision room D,RoundInputCodeDimension.supported room D⟩

end Request

variable {X : Type} {R : Relation} {r n h p i : X → ℕ} {u v : X → Message}

theorem allocation (c k : ℕ) (F : Fits r u) (N : Computes r u (digits n))
    (H : Computes r u (digits h)) (L : Computes r u (digits i)) (P : Computes r u (digits p)) :
    Computes r u (digits fun x => allocationQubits c k (n x) (h x) (i x) (p x)) := by
  have W := plus F P (plus F (times F (number F 2) L) (number F 1))
  have S := plus F (plus F (plus F N H) W) (number F 1)
  exact plus F W (bankWidth_computes c k F N S)

def enlarged (D : Compiler R) (c k n : ℕ) (x : Message) (p : ℕ) :=
  let G := D.toBinary.toReduction.target n x
  let t := extent D.toBinary.toReduction c k n x (2^p)
  (⟨n,G.vertices,G.graph,(2^p * StatementRegister.width x)*2^t⟩ : Instance)

theorem frame_size (D : Compiler R) (c k n : ℕ) (x : Message) (p : ℕ) :
    2^allocationQubits c k n (D.toBinary.toReduction.target n x).vertices x.length p =
      (enlarged D c k n x p).d := by
  rw [allocationQubits,allocationBank_eq D.toBinary.toReduction]
  simp only [enlarged,StatementRegister.width_eq_pow,pow_add]

theorem graph_input (D : Compiler R) (c k : ℕ) (F : Fits r u)
    (N : Computes r u (digits n)) (V : Computes r u v) (P : Computes r u (digits p)) :
    Computes r u (fun b => (enlarged D c k (n b) (v b) (p b)).input) := by
  obtain ⟨H,G⟩ := graphTable D F N V
  have Q := allocation c k F N H (HonestImplementationBits.len F V) P
  have E : Computes r u (fun b => encodeNat (enlarged D c k (n b) (v b) (p b)).d) :=
    (ProverInitializationRow.power F Q).output fun b => congrArg encodeNat (frame_size D c k _ _ _)
  exact mk F N (mk F H (WordAlgorithmSlice.join F E G))

end
end OwfCommit.PrintedCircuit
