import OwfCommit.Circuits.Interactions.InteractionCostTrace
import OwfCommit.Circuits.Participants.Selector
import OwfCommit.Circuits.Participants.Sender

/-!
# Resource charges for recorded controller calls

The selector charge includes its unary generator, all NAND layers for the
header and the switches, and the bounded input and address ports. The network
budget also pays the original packet and reader clocks, parser and all quantum
locations. In addition we count allocation, disposal, measured qubits, a
length-delimited outcome and a scan and copy of the reader output.

All costs refer to the hardware interfaces. A packet is already available
as input. Only the bounded prefix is inspected. The semantic PMF and matrix
operations are not classical algorithms for simulating quantum states.
-/

namespace OwfCommit.CircuitInteractionCost

open CircuitModel (Network Interface Port)
open CircuitSelector (Tables Source Job)
open CircuitBoolean (Clock)
open WordAlgorithmGrowth
open StackProgramUnary (ones)
open NPRowCodec (encodeNat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
set_option maxRecDepth 2300

variable (B : Network) (T : Tables)

private theorem initial_width (j : Job) :
    j.prepare.bits + j.prepare.port.env ≤ j.limit := by
  by_cases good : j.Good
  · rw [Job.prepare,dite_eq_left good]
    change j.memory + (j.port good).env ≤ j.limit
    rw [Job.port_env,Job.env,ite_eq_left good,Nat.add_sub_of_le good.2.2.2.1]
    exact j.width good
  · rw [Job.prepare,dite_eq_right good]
    exact Nat.zero_le _

theorem source_width (n : ℕ) :
    (B.denote.source n).bits + (B.denote.source n).port.env ≤ B.gates.limit n := by
  unfold Network.denote
  dsimp only
  rw [← CircuitSelector.initial_eq]
  exact initial_width _

private theorem cast_env {a b : ℕ} (v : Port a) (e : a = b) :
    (e ▸ v : Port b).env = v.env := by subst b; rfl

private theorem selected_width (j : Job) (d : ℕ) (dim : j.Good → 2^j.memory = d) :
    ((j.select d dim).getD (Port.idle d)).env ≤ j.limit := by
  unfold Job.select
  split
  · rename_i good
    rw [Option.getD_some,cast_env,j.port_env,Job.env,ite_eq_left good]
    exact (Nat.sub_le ..).trans (j.width good)
  · exact Nat.zero_le _

theorem measured_width (n d : ℕ) (w : Message) :
    (B.denote.select n d w).1.env ≤ B.gates.limit n := by
  have e : (B.denote.select n d w).1 = (B.denote.load n d w).getD (Port.idle d) := by
    unfold Interface.select
    cases B.denote.load n d w <;> rfl
  rw [e]
  change ((CircuitModel.call _ d _).getD (Port.idle d)).env ≤ _
  rw [← CircuitSelector.invoke_eq]
  exact selected_width _ _ _

theorem outcome_length {q : ℕ} (i : Fin (2^q)) : (encodeNat i.val).length ≤ 2*q+1 := by
  have le : Nat.clog 2 (i.val+1) ≤ q := Nat.clog_le_of_le_pow i.isLt
  rw [NPRowCodec.encodeNat_length]
  omega

theorem report_length (n : ℕ) (enabled : Bool) (w m c : Message)
    (h : SharedOpening.decodeReport (B.denote.result n enabled w) = some (m,c)) :
    m.length + c.length ≤ B.reader.limit n :=
  (SharedOpening.decodeReport_length h).trans (B.denote.read_length ..)

namespace Request

/-- An observation can also be a basis-label lookup on the unmeasured
private register. Its input has at most one bit per private qubit. -/
def width (n : ℕ) : Request → ℕ
  | .boot => (B.denote.source n).port.env
  | .invoke d w => (B.denote.select n d w).1.env
  | .observe _ => (B.denote.source n).bits

theorem width_le (n : ℕ) (r : Request) : r.width B n ≤ B.gates.limit n := by
  cases r with
  | boot => exact (Nat.le_add_left ..).trans (source_width B n)
  | invoke d w => exact measured_width B n d w
  | observe w => exact (Nat.le_add_right ..).trans (source_width B n)

/-- Charge the applicable switch array using the length of the actual
padded key. The standalone reader does not invoke a quantum selector. -/
def selector (n : ℕ) : Request → ℕ
  | .boot => T.generator.fuel n + T.boot.charge (ones n).length (B.gates.limit n)
  | .invoke d w => T.generator.fuel n +
      T.call.charge ((Source.network B).key ⟨n,d,w⟩).length (B.gates.limit n)
  | .observe _ => 0

theorem selector_le (n : ℕ) (r : Request) : r.selector B T n ≤ T.budget (Source.network B) n := by
  cases r with
  | boot =>
    rw [selector,show (ones n).length = n from List.length_replicate]
    exact Nat.le_add_right ..
  | invoke d w =>
    rw [selector,Source.key_length]
    exact Nat.add_le_add_right (Nat.le_add_right ..) _
  | observe _ => exact Nat.zero_le _

def controller (n : ℕ) : Request → ℕ
  | .observe _ => B.reader.cost n + B.reader.layerWork n
  | _ => B.budget n

theorem controller_le (n : ℕ) (r : Request) : r.controller B n ≤ B.budget n := by
  cases r with
  | observe _ =>
    rw [controller,Network.budget]
    omega
  | _ => exact le_rfl

def work (n : ℕ) (r : Request) :=
  r.controller B n + r.selector B T n +
    (2*B.gates.limit n + r.width B n + (2*r.width B n+1) + 2*(B.reader.limit n+1))

end Request

def allowance (n : ℕ) :=
  B.budget n + T.budget (Source.network B) n +
    (5*B.gates.limit n + 1 + 2*(B.reader.limit n+1))

theorem work_le (n : ℕ) (r : Request) : r.work B T n ≤ allowance B T n := by
  apply Nat.add_le_add (Nat.add_le_add (r.controller_le B n) (r.selector_le B T n))
  have le := r.width_le B n
  omega

theorem allowance_poly (H : T.Implements (Source.network B)) : Poly id (allowance B T) :=
  (B.polynomial.add H.polynomial).add
    ((((const id 5).mul B.gates.limit_poly).add (const id 1)).add
      ((const id 2).mul (B.reader.limit_poly.add (const id 1))))

def work (n : ℕ) (xs : List Request) := (xs.map (Request.work B T n)).sum

theorem work_bound (n : ℕ) (xs : List Request) : work B T n xs ≤ xs.length * allowance B T n := by
  induction xs with
  | nil => simp [work]
  | cons x xs ih =>
    rw [work,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (work_le B T n x)

theorem Trace.total {X : Type} {μ : PMF X} {k : ℕ} (A : Trace μ k)
    (n : ℕ) (z : X × List Request) (h : z ∈ A.law.support) :
    work B T n z.2 ≤ k * allowance B T n :=
  (work_bound B T n z.2).trans (Nat.mul_le_mul_right _ (A.count z h))

end
end OwfCommit.CircuitInteractionCost
