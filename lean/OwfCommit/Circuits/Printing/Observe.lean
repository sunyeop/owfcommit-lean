import OwfCommit.Circuits.Printing.Description
import OwfCommit.Circuits.PrivateRegisters.Complete

/-!
# Running the emitted circuit on the original private input

Include the measured record and its reader in the result. On the
non-qubit branch the private input is a spectator. Reindexing it into
the reference here expresses the identity extension of the device.
-/
namespace OwfCommit.PrintedCircuit

open ArgumentReduction ClassicalInteraction OutputChannel
open TranscriptCircuit (Subject Simulator SlotsDecoder fit_statement)
open PrivateDimension (Plan inactiveVerifier one plan direct silent front reindexChannel bypass_reindex)
open CircuitFrames (unpack)
open TranscriptBuffer (Processor)
open TranscriptBridge (Event)
open UniformDirectedCompiler (Compiler)
open CompiledViews (withReference)
open CanonicalCircuit (readCircuit Packet readCircuit_eq decode_code)
open FrontierCircuit (alphabet)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 3200

structure Observation (d r : ℕ) where
  labels : ℕ
  read : Fin labels → List Event
  state : Operator ((d*labels)*r)

def observePlan {d r : ℕ} (O : Plan d) (ρ : JointOperator d r) : Observation d r :=
  ⟨O.size,O.read,(withReference O.channel r).apply (jointToOperator ρ)⟩

variable {R : Relation} (D : Compiler R) {H : Processor} (S : Simulator H) (A : Subject)
  (b : Request)

local notation "D₀" => D.toBinary.toReduction

/-- Interpretation uses the common readout circuit, the public request,
a unary capacity and the circuit itself. The graph compiler and the
verifier do not enter this definition. -/
def executeDevice (L : SlotsDecoder H) (b : Request) (B : ℕ) (s : Message)
    {r : ℕ} (ρ : JointOperator b.d r) : Option (Observation b.d r) :=
  let a := (b.n+1)^2*(B+2)
  if hd : 2^Nat.clog 2 b.d = b.d then
    (executeClean s b.x b.d a r ρ (fit_statement b.x hd (power_fit a))).map fun σ =>
      ⟨_,L.read b.n B,σ⟩
  else
    (executeClean s b.x 1 a (b.d*r) (front ρ) (fit_statement b.x one (power_fit a))).map
      fun σ => ⟨_,L.read b.n B,(reindexChannel b.d (2^a) r).apply σ⟩

def observe (L : SlotsDecoder H) (b : Request) (s : Message) {r : ℕ}
    (ρ : JointOperator b.d r) : Option (Observation b.d r) :=
  executeDevice L b (unpack s).1 (unpack s).2 ρ

theorem observed {r : ℕ} (ρ : JointOperator b.d r) :
    executeDevice S.reader b (roomOf D S A b) (output D S A b) ρ =
      some (observePlan (plan D₀ S A b.n b.x b.d) ρ) := by
  by_cases hd : 2^Nat.clog 2 b.d = b.d
  · rw [roomOf,ite_eq_left hd,output,dite_eq_left hd,plan,dite_eq_left hd]
    dsimp only [executeDevice]
    rw [dite_eq_left hd]
    erw [clean_result D₀ S A b.n b.x b.d hd r ρ]
    rfl
  · rw [roomOf,ite_eq_right hd,output,dite_eq_right hd,plan,dite_eq_right hd]
    dsimp only [executeDevice]
    rw [dite_eq_right hd]
    erw [clean_result D₀ S inactiveVerifier b.n b.x 1 one (b.d*r) (front ρ)]
    dsimp only [silent,observePlan]
    rw [bypass_reindex]
    rfl

def Valid (s : Message) : Prop :=
  ∃ (q : ℕ) (C : Circuit q), readCircuit s = some ⟨q,C⟩ ∧
    Circuit.IsOver alphabet C ∧ q+C.length+2 ≤ s.length

theorem valid (P : Packet) : Valid P.code := by
  refine ⟨P.width,P.circuit,?_,P.fixed,P.size⟩
  rw [readCircuit_eq,decode_code,Option.map_some]
  rfl

theorem result_valid : Valid (output D S A b) := by
  unfold output
  split <;> exact valid _

end
end OwfCommit.PrintedCircuit
