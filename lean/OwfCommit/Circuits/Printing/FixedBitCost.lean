import OwfCommit.Circuits.Printing.FixedBit
import OwfCommit.Circuits.Printing.BoxCost
import OwfCommit.Circuits.Printing.PreparedCost

/-!
# Charging the original printed bit session

A sender log is allowed to stop at any point. The bound counts printing
the same circuit afresh every time, even for the preparation channel
where the observer's answer is discarded. The time to compute any
one basis label is uniform over all basis indices. Reversible coherent
labelling is charged separately in the physical implementation.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open NativeSenderOpening ProverInstruments ClassicalInteraction
open AdaptiveSender (build)
open CircuitFreshSender (initial)
open CircuitModel (machine Network Interface)
open FrontierCircuit (Device)
open CircuitModel.BitPrefix (law)
open SenderMachine (Query)
open NPRowCodec (encodeNat)
open HonestImplementationTiming (Efficient)
open SharedOpeningProgram (Hardware)
open WordAlgorithmGrowth (Poly)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
set_option maxRecDepth 3400


namespace FixedBit

variable (A : FixedBit) (F : Panel A.first.circuit) (G : Panel A.later.circuit)

def BitsAt (n : ℕ) (w : Message) := Bits (A.later.extra (A.later.clip n w))

structure SendLog (n j : ℕ) where
  transcript : Transcript
  control : Message
  suffix : A.BitsAt n (Query.send n j transcript control).encode

structure OpenLog (n : ℕ) where
  transcript : Transcript
  control : Message
  prep : A.BitsAt n (Query.prepare n transcript control).encode
  index : Fin (2^A.first.data n)
  result : A.BitsAt n (Query.read n transcript control).encode

structure Session (P : BitProtocol) (n : ℕ) where
  send : ∀ j : Fin (P.rounds n), Option (A.SendLog n j.val)
  opening : Option (A.OpenLog n)

def sendCharge (n j : ℕ) : Option (A.SendLog n j) → ℕ
  | none => 0
  | some e => A.later.actual G (A.later.clip n (Query.send n j e.transcript e.control).encode)
      e.suffix

def endCharge (n : ℕ) : Option (A.OpenLog n) → ℕ
  | none => 0
  | some e =>
    let p := (Query.prepare n e.transcript e.control).encode
    let l := (Query.label n e.transcript e.control).encode ++ encodeNat e.index.val
    let d := (Query.read n e.transcript e.control).encode
    A.later.actual G (A.later.clip n p) e.prep +
      (A.later.earlyCost (A.later.clip n l) + A.later.actual G (A.later.clip n d) e.result)

theorem send_le (n j : ℕ) (s : Option (A.SendLog n j)) :
    A.sendCharge G n j s ≤ A.later.time G n := by
  cases s with
  | none => exact Nat.zero_le _
  | some e => exact A.later.actual_le G _ e.suffix

theorem end_le (n : ℕ) (s : Option (A.OpenLog n)) :
    A.endCharge G n s ≤ 2*A.later.time G n := by
  cases s with
  | none => exact Nat.zero_le _
  | some e =>
    rw [two_mul]
    exact Nat.add_le_add (A.later.actual_le G _ e.prep)
      (A.later.together G _ _ _ rfl e.result)

variable (P : BitProtocol)

def charge (n : ℕ) (s : A.Session P n) :=
  A.first.firstCost F n + ((∑ j : Fin (P.rounds n), A.sendCharge G n j.val (s.send j)) +
    A.endCharge G n s.opening)

def budget (n : ℕ) := A.first.total F n + (P.rounds n + 2)*A.later.time G n

theorem session (n : ℕ) (s : A.Session P n) : A.charge F G P n s ≤ A.budget F G P n := by
  unfold charge budget
  rw [Nat.add_mul]
  refine Nat.add_le_add (Nat.le_add_right ..) (Nat.add_le_add ?_ (A.end_le G n s.opening))
  calc
    _ ≤ ∑ _ : Fin (P.rounds n), A.later.time G n :=
      Finset.sum_le_sum fun j _ => A.send_le G n j.val (s.send j)
    _ = _ := by simp

theorem budget_poly (p : Poly id P.rounds) : Poly id (A.budget F G P) :=
  (A.first.cost F).bound.add
    ((p.add (WordAlgorithmGrowth.const id 2)).mul (A.later.time_poly G))

structure Cost : Prop where
  first : A.first.Cost F
  later : A.later.Cost G
  polynomial : Poly id (A.budget F G P)
  elapsed : ∀ n (s : A.Session P n), A.charge F G P n s ≤ A.budget F G P n

theorem cost (p : Poly id P.rounds) : A.Cost F G P :=
  ⟨A.first.cost F,A.later.cost G,A.budget_poly F G P p,A.session F G P⟩

end FixedBit
end
end OwfCommit.PrintedCircuit.Static.Window
