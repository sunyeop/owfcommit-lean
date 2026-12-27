import OwfCommit.Extraction.HonestSuffix.Basic
import OwfCommit.Extraction.HonestSuffix.Code

/-! Fixed-clock triangular source jobs. The sender still sees a fresh
row at each pivot and a separate blank acknowledgment. -/
namespace OwfCommit.SourceJob

open ClassicalInteraction InteractiveHashing
open MeasuredProgramPlan (Plan Bounded)
open ResponseSamplerLocal (bind constant map bounded_bind bounded_map)
open ResponseSamplerLoop (loop)
open SenderMachine (Program memory width)
open HonestSuffixCode (Point)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev State := Option Point

def relay (rule : PublicStop.Rule) (n : ℕ) (t : Transcript) (word : Message) :
    Option (Message × Message) → State
  | none => none
  | some (m,c) =>
    let reply := if rule.valid n t && rule.senderOK n t m then word else []
    let next := t ++ [(m,reply)]
    if rule.valid n next then some (next,c) else none

variable (A : Program) (n k : ℕ) (rule : PublicStop.Rule)

def exchange (j : ℕ) (word : Message) : State → Plan State (memory A n) k
  | none => constant none
  | some (t,c) => map (SenderCircuitPlan.send A n k j t c) (relay rule n t word)

def act (j pos c : ℕ) (q : State) : Plan State (memory A n) k :=
  bind (HonestSuffixCoins.draw (width A n) k c) 1 fun x =>
    bind (exchange A n k rule j (encodeRow pos x) q) 1 (exchange A n k rule (j+1) [])

def tick (j m w pos i : ℕ) :=
  act A n k rule (j+2*i) (pos+i) (w+(m-(i+1)))

def rows (j m w pos : ℕ) (q : State) :=
  loop q 3 (tick A n k rule j m w pos) m

def block (j m w i : ℕ) := rows A n k rule (j+i*(2*m)) m w 0

def plan (j m w count : ℕ) (q : State) :=
  loop q (m*3) (block A n k rule j m w) count

theorem exchange_bounded (bound : A.gates.fuel n ≤ k) (j : ℕ) (word : Message) (q : State) :
    Bounded (exchange A n k rule j word q) 1 := by
  rcases q with _ | ⟨t,c⟩
  · exact ResponseSamplerLocal.bounded_constant _ _
  · exact bounded_map _ _ _ (SenderCircuitPlan.send_bounded A n k bound j t c)

theorem rows_bounded (j m w pos : ℕ) (q : State)
    (bound : A.gates.fuel n ≤ k) (cap : w+m ≤ k) :
    Bounded (rows A n k rule j m w pos q) (m*3) := by
  apply ResponseSamplerLoop.bounded
  intro i _ s
  have h : w+(m-(i+1)) ≤ k := by omega
  exact bounded_bind _ _ _ (HonestSuffixCoins.bounded (width A n) k _ h) fun x =>
    bounded_bind _ _ _ (exchange_bounded A n k rule bound (j+2*i) (encodeRow (pos+i) x) s)
      (exchange_bounded A n k rule bound (j+2*i+1) [])

theorem bounded (j m w count : ℕ) (q : State)
    (bound : A.gates.fuel n ≤ k) (cap : w+m ≤ k) :
    Bounded (plan A n k rule j m w count q) (count*(m*3)) := by
  apply ResponseSamplerLoop.bounded
  intro i _ s
  exact rows_bounded A n k rule _ m w 0 s bound cap

end
end OwfCommit.SourceJob
