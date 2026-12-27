import OwfCommit.Circuits.Transcript.SlotsDecode
import OwfCommit.Circuits.Transcript.ReplayGraph
import OwfCommit.Circuits.Honest.HonestRuns
import OwfCommit.Circuits.GateLists.BooleanLayout

/-!
# One P-uniform NAND family for complete transcript readout

The circuit receives unary n and B followed by the literal measured bank.
Its output is the canonical event encoding. The specification covers
all observed labels, including arbitrary simulator outputs. A single
generator and polynomial wire bound cover all capacities under a given
polynomial envelope.
-/
namespace OwfCommit.TranscriptCircuit

open FiniteGateSet (basis)
open TranscriptBridge (Event)
open TranscriptBuffer (Processor encode decode decode_encode)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pack pair pack_len head tail)
open WordAlgorithmFlush (fits_of_computes)
open CircuitHonest (run run_computable run_eq)
open CircuitBoolean (Direct Layout)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 2400

theorem slots_history_computes (H : Processor) {X : Type} {r n B : X → ℕ}
    {u : X → Message} {a : ∀ x, Fin (2^((n x+1)^2*(B x+2)))}
    (F : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits B))
    (A : Computes r u (fun x => List.ofFn ((basis _).symm (a x)))) :
    Computes r u (fun x => encode ((slots (B x) (n x)).history H (a x))) :=
  slots_collect_computes H (a := a) F N D A

def slotsInput (n B : ℕ) (a : Fin (2^((n+1)^2*(B+2)))) :=
  pack n (pack B (List.ofFn ((basis _).symm a)))

def slotsWidth (n B : ℕ) := n + (B + ((n+1)^2*(B+2)+1) + 1)

@[simp] theorem slotsInput_length (n B : ℕ) (a : Fin (2^((n+1)^2*(B+2)))) :
    (slotsInput n B a).length = slotsWidth n B := by
  rw [slotsInput,pack_len,pack_len,List.length_ofFn]
  rfl

private abbrev Input := Σ n B : ℕ, Fin (2^((n+1)^2*(B+2)))

private theorem slots_program (H : Processor) {X : Type} (n B : X → ℕ)
    (a : ∀ x, Fin (2^((n x+1)^2*(B x+2)))) :
    Computes (fun x => (slotsInput (n x) (B x) (a x)).length)
      (fun x => slotsInput (n x) (B x) (a x))
      (fun x => encode ((slots (B x) (n x)).history H (a x))) := by
  let raw := fun x => List.ofFn ((basis _).symm (a x))
  let r := fun x => (pair n (pair B raw) x).length
  have F : Fits r (pair n (pair B raw)) := self r
  have T := tail F
  have G : Fits r (pair B raw) := fits_of_computes T F
  have D : Computes r (pair n (pair B raw)) (digits B) := T.seq (head G)
  have A : Computes r (pair n (pair B raw)) raw := T.seq (tail G)
  exact slots_history_computes H (n := n) (B := B) (a := a) F (head F) D A

theorem slots_machine (H : Processor) :
    ∃ M : Machine, ∀ n B a, Outputs M (slotsWidth n B) (slotsInput n B a)
      (encode ((slots B n).history H a)) := by
  have C := slots_program H (X := Input) (fun x => x.1) (fun x => x.2.1) (fun x => x.2.2)
  obtain ⟨M,exactRun⟩ := WordAlgorithmRelease.machine C (fits_of_computes C (self _))
  refine ⟨M,fun n B a => ?_⟩
  rw [← slotsInput_length n B a]
  exact exactRun ⟨n,B,a⟩

theorem slots_direct (H : Processor) :
    ∃ F : Message → Message, Direct F ∧
      ∀ n B a, F (slotsInput n B a) = encode ((slots B n).history H a) := by
  obtain ⟨M,h⟩ := slots_machine H
  refine ⟨run M,(CircuitBoolean.of_computes (run_computable M)).direct,fun n B a => ?_⟩
  exact run_eq M (h n B a) (slotsInput_length n B a).ge

structure SlotsDecoder (H : Processor) where
  layout : ∀ k, Layout k
  writer : Machine
  writes : ∀ k, Outputs writer k (ones k) (layout k).encode
  output : ∀ n B a, CircuitNP.decode ((layout (slotsWidth n B)).run (slotsInput n B a)) =
    encode ((slots B n).history H a)

namespace SlotsDecoder

theorem build (H : Processor) : Nonempty (SlotsDecoder H) := by
  obtain ⟨F,⟨L,M,emit,good⟩,h⟩ := slots_direct H
  refine ⟨⟨L,M,emit,fun n B a => ?_⟩⟩
  rw [← slotsInput_length n B a,good,h]

variable {H : Processor} (A : SlotsDecoder H)

def read (n B : ℕ) (a : Fin (2^((n+1)^2*(B+2)))) : List Event :=
  (decode (CircuitNP.decode ((A.layout (slotsWidth n B)).run (slotsInput n B a)))).getD []

@[simp] theorem read_eq (n B : ℕ) (a : Fin (2^((n+1)^2*(B+2)))) :
    A.read n B a = (slots B n).history H a := by
  rw [read,A.output,decode_encode]
  rfl

theorem size_le (k : ℕ) :
    (A.layout k).wireCount ≤ (A.layout k).encode.length ∧
      (A.layout k).encode.length ≤ A.writer.fuel k := by
  obtain ⟨a,ran,out⟩ := A.writes k
  have h := A.writer.run_bounds ran
  exact ⟨(A.layout k).size_le,out ▸ h.1.trans h.2⟩

theorem width_poly {L : ℕ → ℕ} (p : Poly id L) :
    Poly id (fun n => slotsWidth n (L n)) := by
  have raw := (((self id).add (const id 1)).pow 2).mul (p.add (const id 2))
  exact (self id).add ((p.add (raw.add (const id 1))).add (const id 1))

theorem budget {L : ℕ → ℕ} (p : Poly id L) :
    ∃ b : ℕ → ℕ, Poly id b ∧ ∀ n B, B ≤ L n →
      (A.layout (slotsWidth n B)).wireCount ≤ b n ∧ A.writer.fuel (slotsWidth n B) ≤ b n := by
  refine ⟨_,(width_poly p).fuel A.writer,fun n B le => ?_⟩
  have width : slotsWidth n B ≤ slotsWidth n (L n) := by
    unfold slotsWidth
    gcongr
  have time := StackProgramCompose.monotone A.writer width
  have h := A.size_le (slotsWidth n B)
  exact ⟨h.1.trans (h.2.trans time),time⟩

end SlotsDecoder
end
end OwfCommit.TranscriptCircuit
