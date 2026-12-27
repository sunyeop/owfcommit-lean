import OwfCommit.Circuits.Ancillas.Family
import OwfCommit.Circuits.Adaptive.VerifierCost

/-!
# Worst-case time of a fresh-work adaptive verifier call

The instruction branch depends on the recorded suffix. At termination
each work qubit is measured once, and the reader sees that entire prefix
followed by the recorded suffix. The bound applies even to outcomes with
zero probability. Rejected queries incur only the public inspection.
-/
namespace OwfCommit.FreshAncilla.Family

open AdaptiveVerifierQuery (Query)
open CircuitDefer (Queries cost)
open CircuitFeedforward (encode)
open AdaptiveVerifier (Active Control size input width fits publicSize
  branch branch_le inspection inspection_poly ceiling ceiling_poly dominates)
open WordAlgorithmGrowth (Poly self const)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 2500

variable (A : Family)

def writer : Control size input (fun x => encode (A.program x)) :=
  Classical.choice (Control.exists_of A.generated.1)

def reader : Control (fun i : Queries (fun x => A.work x + A.records x) => size i.1)
    (fun i => input i.1 ++ List.ofFn i.2) (fun i => A.output i.1 i.2) :=
  Classical.choice (Control.exists_of A.generated.2)

def base (x : A.Domain) :=
  A.writer.clock (size x) + A.reader.clock (size x) + (encode (A.program x)).length +
    (width x + A.work x) + A.records x + (A.program x).length

theorem base_poly : Poly size A.base := by
  have F := fits A.coefficient A.degree
  have U := A.ready.1
  have T := (A.writer.poly.add A.reader.poly).restrict (size (c := A.coefficient) (k := A.degree))
  have I := A.generated.1.length F
  have D := WordAlgorithmJoin.size F U.data
  have R := WordAlgorithmJoin.size F U.records
  have C := WordAlgorithmJoin.size F U.count
  exact (((T.add I).add D).add R).add C

theorem work_poly : Poly size A.work := by
  have d := WordAlgorithmJoin.size (fits _ _) A.ready.1.data
  exact d.mono fun x => Nat.le_add_left _ _

def worst (x : A.Domain) :=
  A.base x + cost (A.program x) + A.work x + A.cap (size x)

theorem worst_poly : Poly size A.worst := by
  have C := WordAlgorithmJoin.size (fits _ _) (A.ready.1.src_cost (fits _ _))
  exact ((A.base_poly.add C).add A.work_poly).add (A.cap_poly.restrict size)

/-- Terminal work bits are unavailable to earlier instructions. -/
def recordBits (x : A.Domain) (h : Bits (A.work x + A.records x)) : Bits (A.records x) :=
  fun j => h (Fin.natAdd (A.work x) j)

@[simp] theorem recordBits_bits (x : A.Domain) (u : Fin (2^A.work x)) (r : Bits (A.records x)) :
    A.recordBits x (bits u r) = r := by
  funext j
  rw [recordBits,bits,Fin.append_right]

def path (x : A.Domain) (h : Bits (A.work x + A.records x)) :=
  A.base x + branch (A.program x) (A.recordBits x h) + A.work x + (A.output x h).length

theorem path_bits (x : A.Domain) (u : Fin (2^A.work x)) (r : Bits (A.records x)) :
    A.path x (bits u r) =
      A.base x + branch (A.program x) r + A.work x + (A.output x (bits u r)).length := by
  rw [path,recordBits_bits]

theorem path_le (x : A.Domain) (h : Bits (A.work x + A.records x)) :
    A.path x h ≤ A.worst x :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (branch_le _ _) _) _) (A.out_le x h)

abbrev History (q : Query) :=
  ∀ p : Active A.coefficient A.degree q, Bits (A.work ⟨q,p⟩ + A.records ⟨q,p⟩)

def charge (q : Query) (h : A.History q) :=
  inspection A.coefficient A.degree q +
    if p : Active A.coefficient A.degree q then A.path ⟨q,p⟩ (h p) else 0

def time (q : Query) :=
  inspection A.coefficient A.degree q +
    if p : Active A.coefficient A.degree q then A.worst ⟨q,p⟩ else 0

theorem active_charge (q : Query) (h : A.History q) (p : Active A.coefficient A.degree q) :
    A.charge q h = inspection A.coefficient A.degree q + A.path ⟨q,p⟩ (h p) := by
  rw [charge,dite_eq_left p]

theorem inactive_charge (q : Query) (h : A.History q) (bad : ¬ Active A.coefficient A.degree q) :
    A.charge q h = inspection A.coefficient A.degree q := by
  rw [charge,dite_eq_right bad,Nat.add_zero]

theorem inactive_time (q : Query) (bad : ¬ Active A.coefficient A.degree q) :
    A.time q = inspection A.coefficient A.degree q := by
  rw [time,dite_eq_right bad,Nat.add_zero]

theorem charge_le (q : Query) (h : A.History q) : A.charge q h ≤ A.time q := by
  unfold charge time
  apply Nat.add_le_add_left
  split
  · exact A.path_le _ _
  · exact le_rfl

theorem time_poly : Poly publicSize A.time := by
  apply ((inspection_poly A.coefficient A.degree).add
    ((ceiling_poly A.worst_poly).restrict publicSize)).mono
  intro q
  unfold time
  apply Nat.add_le_add_left
  split
  · rename_i p
    exact dominates A.worst_poly ⟨q,p⟩
  · exact Nat.zero_le _

theorem polynomial : ∃ c k : ℕ, ∀ q (h : A.History q),
    A.charge q h ≤ c * (q.round.size+1)^k := by
  obtain ⟨c,k,t⟩ := A.time_poly
  exact ⟨c,k,fun q h => (A.charge_le q h).trans (t q)⟩

/-- Additional room for the reset operation of the round schedule. -/
def unitCost (s : ℕ) := ceiling A.time_poly s + (2*s + 1)

theorem unit_poly : Poly id A.unitCost :=
  (ceiling_poly A.time_poly).add (((const id 2).mul (self id)).add (const id 1))

theorem unit_mono : Monotone A.unitCost := by
  intro s t h
  unfold unitCost ceiling
  gcongr

theorem charge_unit (q : Query) (h : A.History q) :
    A.charge q h ≤ A.unitCost q.round.size :=
  ((A.charge_le q h).trans (dominates A.time_poly q)).trans (Nat.le_add_right _ _)

end
end OwfCommit.FreshAncilla.Family
