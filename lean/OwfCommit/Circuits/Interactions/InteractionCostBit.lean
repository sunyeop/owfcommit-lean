import OwfCommit.Circuits.Interactions.InteractionCostPorts
import OwfCommit.Circuits.GateLists.NandSender

/-!
# Total cost of a bit sender

There is one initialization, one adaptive action per live interaction,
then preparation, basis labelling and the distinguishing operation. A
single label circuit supplies both bit and witness. No measurement of the
opening register is inserted. The bound charges one lookup of the label
function on its index register, not an enumeration of basis states.
-/

namespace OwfCommit.CircuitInteractionCost.Bit

open NativeSenderOpening PrefixExecution
open CircuitModel (Network)
open SenderMachine (Query)
open CircuitSelector (Tables Source)
open WordAlgorithmGrowth
open NPRowCodec (encodeNat)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
set_option maxRecDepth 2200

variable (B : Network) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)
local notation "C" => B.denote.sender n

def send (j : ℕ) (p : Position C P n) : Request :=
  .invoke (B.denote.memory n) (Query.send n j p.transcript p.control).encode

def terminal : Option (Position C P n) → List Request
  | none => []
  | some p =>
    [.invoke (B.denote.memory n) (Query.prepare n p.transcript p.control).encode,
     .observe (Query.label n p.transcript p.control).encode,
     .invoke (B.denote.memory n) (Query.read n p.transcript p.control).encode]

theorem label (t : Transcript) (c : Message) (i : Fin (C).output) :
    let suffix := encodeNat i.val
    let w := B.denote.read n ((Query.label n t c).encode ++ suffix)
    suffix.length ≤ 2*B.gates.limit n+1 ∧
      ((C).bit t c i,(C).witness t c i) = (w.headD false,w.drop 1) ∧
      w.length ≤ B.reader.limit n := by
  have le := source_width B n
  have small := outcome_length (q := (B.denote.source n).bits) i
  exact ⟨by omega,rfl,B.denote.bound n _⟩

def count (P : BitProtocol) (n : ℕ) := P.rounds n + 4

def trace : Trace (run C P n live) (count P n) :=
  let prefixRun := Trace.run (process C P n live) (Trace.once _ .boot)
    (b := 1) (fun j p => Trace.once _ (send B P n j p)) (P.rounds n)
  (prefixRun.finish (b := 3) (terminal B P n) (by
    intro o
    cases o <;> simp [terminal])).relax (by simp [count]; omega)

/-- Forgetting resource records recovers the joint law of the receiver
tape, transcript, control, quantum state and its own opening test. -/
theorem retained :
    (trace B P n live).law.map (fun z => z.1.map (CircuitModel.BitPrefix.retain C P n)) =
      CircuitModel.BitPrefix.law C P n live := by
  unfold CircuitModel.BitPrefix.law
  conv_rhs => rw [← (trace B P n live).erase,PMF.map_comp]
  rfl

theorem total (p : Poly id P.rounds) :
    ∃ (T : Tables) (H : T.Implements (Source.network B)) (budget : ℕ → ℕ),
      H.replace B.denote = B.denote ∧ Poly id budget ∧
      ∀ n live z, z ∈ (trace B P n live).law.support →
        z.2.length ≤ P.rounds n + 4 ∧ work B T n z.2 ≤ budget n := by
  obtain ⟨T,H,e⟩ := CircuitSelector.network B
  exact ⟨T,H,fun i => count P i * allowance B T i,e,
    (p.add (const id 4)).mul (allowance_poly B T H),fun i l z hz =>
    ⟨(trace B P i l).count z hz,(trace B P i l).total B T i z hz⟩⟩

theorem constructed {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    ∃ (T : Tables) (H : T.Implements (Source.network B)) (budget : ℕ → ℕ),
      H.replace B.denote = B.denote ∧ Poly id budget ∧
      ∀ n live z, z ∈ (trace B (protocol hf) n live).law.support →
        z.2.length ≤ (protocol hf).rounds n + 4 ∧ work B T n z.2 ≤ budget n :=
  total B _ (StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds)

end
end OwfCommit.CircuitInteractionCost.Bit
