import OwfCommit.Circuits.Participants.RoundSize
import OwfCommit.Circuits.GateLists.NandCompiler
import OwfCommit.Circuits.Participants.Verifier

/-!
# A size-uniform NAND verifier with an explicit classical input port

The wiring is indexed by the public round size. An oversized request
has the same action as a disabled gate array. This rule concerns the
request, before the measured bits are appended. The public size itself
is recovered from the original bytes when compiling the verifier.
-/
namespace OwfCommit.CircuitModel

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmPredicate (iteWord natLt)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open AdaptiveVerifierQuery (Query)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2500

/-- The exponents and the two finite generators are fixed once. -/
structure NandVerifier where
  logic : Network
  coefficient : ℕ
  degree : ℕ

namespace NandVerifier
variable (A : NandVerifier)

def limit (s : ℕ) := A.coefficient * (s+1)^A.degree

def denote : Interface := { A.logic.denote with
  load := fun s d w =>
    if A.limit s < w.length then none else A.logic.denote.load s d w }

theorem limit_poly : Poly id A.limit := ⟨A.coefficient,A.degree,fun _ => le_rfl⟩

theorem budget : Poly id (fun s => A.logic.budget s + (A.limit s + 1)) :=
  A.logic.polynomial.add (A.limit_poly.add (const _ 1))

/-- The rejection decision needs only the first L+1 symbols. -/
theorem oversize (s : ℕ) (w : Message) :
    A.limit s < w.length ↔ A.limit s < (w.take (A.limit s+1)).length := by
  rw [List.length_take]
  omega

def gatePacket (s : ℕ) (w : Message) : Message :=
  if A.limit s < w.length then []
  else Network.packet (A.logic.gates.limit s) [true] (A.logic.gates.value s w)

theorem gate_map : ClassicalMap A.gatePacket := by
  intro Y r n a w F N W
  have bound := WordAlgorithmMul.fuel F N A.coefficient A.degree
  have long := natLt F bound (HonestImplementationBits.len F W)
  have gate := Network.packet_computes F (A.logic.gates.limit_computes F N)
    (WordAlgorithmRelease.literal F [true]) (A.logic.gates.value_computes F N W)
  exact iteWord F long (WordAlgorithmRelease.erase F) gate

abbrev size (q : Query) := q.round.size

/-- Compile at the true public clock, even though the input does not start
with a unary size field. Every returned result on a long input is empty. -/
theorem gates :
    ∃ M : Machine, Metered size Query.encode
      (fun q => A.gatePacket q.round.size q.encode) A.limit M := by
  have F := full_input size Query.encode
  have data : Computes (fullSize size Query.encode) Query.encode
      (fun q : Query => q.encode ++ []) := by
    simpa only [List.append_nil] using identity (fullSize size Query.encode) Query.encode
  have N := CircuitRoundSize.query_size (q := id) (tail := fun _ => []) F data
    (full_parameter size Query.encode)
  exact metered A.limit_poly (A.gate_map F N (identity _ _))

abbrev key (x : Query × Message) := x.1.encode ++ x.2
abbrev querySize (x : Query × Message) := x.1.round.size

theorem reader :
    ∃ M : Machine, ∀ (q : Query) (u : Message), q.encode.length ≤ A.limit q.round.size →
      u.length ≤ A.logic.gates.limit q.round.size →
      Outputs M q.round.size (q.encode ++ u) (A.denote.read q.round.size (q.encode ++ u)) := by
  have F := full_input querySize key
  have N := CircuitRoundSize.query_size (q := Prod.fst) (tail := Prod.snd) F
    (identity _ _) (full_parameter querySize key)
  have bound := A.limit_poly.add A.logic.gates.limit_poly
  obtain ⟨M,h⟩ := metered bound (A.logic.read_map F N (identity _ _))
  refine ⟨M,fun q u l s => h.fits (q,u) ?_⟩
  simp only [key,List.length_append]
  exact Nat.add_le_add l s

end NandVerifier
end
end OwfCommit.CircuitModel
