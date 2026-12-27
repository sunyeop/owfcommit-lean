import OwfCommit.Circuits.Printing.TraceCost
import OwfCommit.Circuits.Printing.Game

/-!
# Charging all native sender circuits, including a stopped session

One public size fixes the inspection window, but the length used to
generate the circuit is the actual clipped request length. The upper
bound counts a fresh unary generator call at every invocation.
-/
namespace OwfCommit.PrintedCircuit.Static.Sender

open AdaptiveSender (Input input fits)
open AdaptiveVerifier (ceiling ceiling_poly dominates)
open WordAlgorithmGrowth (Poly const)
open SenderMachine (Query)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 2900

variable (A : Sender) (G : Panel A.circuit)

def printCost (n : ℕ) (w : Message) := G.run (input (A.clip n w)).length

theorem charges :
    Poly Input.n (fun x : A.Domain => G.run (input x).length) :=
  G.run_poly.compose (a := fun x : A.Domain => (input x).length) (fits _ _)

def ceilingCost (n : ℕ) := ceiling (A.charges G) n

theorem limit_poly : Poly id (A.ceilingCost G) := ceiling_poly (A.charges G)

theorem print_le (n : ℕ) (w : Message) :
    A.printCost G n w ≤ A.ceilingCost G n := dominates (A.charges G) (A.clip n w)

def sendCost (n j : ℕ) : Option (A.install.SendLog n j) → ℕ
  | none => 0
  | some e => A.printCost G n (Query.send n j e.transcript e.control).encode

def endCost (n : ℕ) : Option (A.install.OpeningLog n) → ℕ
  | none => 0
  | some e => A.printCost G n (Query.prepare n e.transcript e.control).encode +
      A.printCost G n (Query.read n e.transcript e.control).encode

theorem send_le (n j : ℕ) (e : Option (A.install.SendLog n j)) :
    A.sendCost G n j e ≤ A.ceilingCost G n := by
  cases e with
  | none => exact Nat.zero_le _
  | some _ => exact A.print_le G _ _

theorem end_le (n : ℕ) (e : Option (A.install.OpeningLog n)) :
    A.endCost G n e ≤ 2 * A.ceilingCost G n := by
  cases e with
  | none => exact Nat.zero_le _
  | some _ =>
    rw [two_mul]
    exact Nat.add_le_add (A.print_le G _ _) (A.print_le G _ _)

variable (P : BitProtocol)

def charge (n : ℕ) (s : A.install.Session P n) :=
  A.install.sessionCharge P n s +
    (A.printCost G n (Query.source n).encode +
      (∑ j : Fin (P.rounds n), A.sendCost G n j.val (s.send j)) + A.endCost G n s.opening)

def budget (n : ℕ) := A.install.budget P n + (P.rounds n+3)*A.ceilingCost G n

theorem session (n : ℕ) (s : A.install.Session P n) :
    A.charge G P n s ≤ A.budget G P n := by
  refine Nat.add_le_add (A.install.session_le P n s) ?_
  have b : (∑ j : Fin (P.rounds n), A.sendCost G n j.val (s.send j)) ≤
      P.rounds n * A.ceilingCost G n := by
    calc
      _ ≤ ∑ _ : Fin (P.rounds n), A.ceilingCost G n :=
        Finset.sum_le_sum fun j _ => A.send_le G n j.val (s.send j)
      _ = _ := by simp
  have t := A.print_le G n (Query.source n).encode
  have f := A.end_le G n s.opening
  rw [Nat.add_mul]
  omega

theorem polynomial (p : Poly id P.rounds) : Poly id (A.budget G P) :=
  (A.install.budget_poly P p).add ((p.add (const id 3)).mul (A.limit_poly G))

/--
The sender has one polynomial running-time bound for all sessions,
including the charge for generating and reading each circuit.
-/
def Cost : Prop :=
  A.install.Cost ∧ Poly id (A.budget G P) ∧
    ∀ n (s : A.install.Session P n), A.charge G P n s ≤ A.budget G P n

theorem cost (p : Poly id P.rounds) : A.Cost G P :=
  ⟨A.install.cost,A.polynomial G P p,A.session G P⟩

end
end OwfCommit.PrintedCircuit.Static.Sender
