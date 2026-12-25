import V19TailProofLaw
import V19TailProofBit

/-! Internal honest suffix pivots on the native sender. The same schedule
works through retained coordinates by supplying their live send law. -/
namespace OwfCommit.V19TailProof

open ClassicalInteraction InteractiveHashing NativeSenderOpening
open V19FlowProofPlan (Plan Bounded)
open V19ResponderProofLink (Relation Live)
open V19UniformSender (Program memory width interpreter)
open V19TailProofLaw (Mix)
open V19CHVWireOracle (Coordinate)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (A : Program) (n k : ℕ) (guard : Transcript → Bool) (offset : ℕ)

def stage : V19TailProofLoop.Stage (Transcript × Message) (width A n) k :=
  V19TailProofBit.bit (V19SendProofPlan.send A n k) guard offset

def honest (m w pos : ℕ) (q : Transcript × Message) :
    Plan (Option (PublicTranscript m w × Transcript × Message)) (memory A n) k :=
  V19TailProofLaw.program (stage A n k guard offset) m w pos q

theorem bounded (m w pos : ℕ) (q : Transcript × Message)
    (bound : A.gates.fuel n ≤ k) (cap : w+m ≤ k) :
    Bounded (honest A n k guard offset m w pos q) (m*3) :=
  V19TailProofLaw.bounded (stage A n k guard offset) m w pos q cap
    (V19TailProofBit.bounded _ guard (V19SendProofPlan.send_bounded A n k bound) offset)

theorem live {C : Circuit} {R : Relation C.memory (memory A n)}
    (f : C.Control → Message) (zero : R 0 0) (mix : Mix R)
    (send : ∀ j t c, Live R R (fun z => (z.1,f z.2))
      (V19SendProofPlan.send A n k j t (f c)) 1
      (V19HeavyParentInstrument.Program.send (C.send j t c)))
    (m w pos : ℕ) (q : Coordinate C) (cap : w+m ≤ k) :
    Live R R (fun a => (a.1,a.2.1,f a.2.2))
      (honest A n k guard offset m w pos (q.1,f q.2)) (m*3)
      (V19CHVWireOracle.honest C guard offset m w pos q) :=
  V19TailProofLaw.live (stage A n k guard offset) (C := C) (guard := guard) (offset := offset)
    (fun a => (a.1,f a.2)) (V19TailProofBit.live _ guard (C := C) f zero send offset)
    mix m w pos cap q

theorem native (P : BitProtocol) (m w pos : ℕ) (q : Transcript × Message)
    (bound : A.gates.fuel n ≤ k) (cap : w+m ≤ k) :
    Live (fun E F => E = F) (fun E F => E = F) id
      (honest A n k guard offset m w pos q) (m*3)
      (V19CHVWireOracle.honest (interpreter.circuit P A n) guard offset m w pos q) :=
  live A n k guard offset (C := interpreter.circuit P A n) (R := fun E F => E = F)
    id rfl V19TailProofLaw.mix_eq (V19SendProofLaw.live P A n k bound) m w pos q cap

end
end OwfCommit.V19TailProof
