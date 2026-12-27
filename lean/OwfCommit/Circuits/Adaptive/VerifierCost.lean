import OwfCommit.Circuits.Adaptive.VerifierFamily

/-!
# Charging a source verifier query

This accounting model counts TM0 transitions by their clocks, the
number of symbols inspected at the guard, binary dimension width,
code and reply lengths, data and record widths, one dispatch per
instruction, and all active gates, NANDs and measurements. A branch
reads the same previous records as the corresponding Kraus operator.
No sum over exponentially many histories is charged.
-/
namespace OwfCommit.AdaptiveVerifier

open AdaptiveVerifierQuery (Query)
open CircuitDefer (Program Op enabled cost Queries)
open CircuitFeedforward (encode)
open CircuitTMReverse (Symbol)
open UniformTuringMachine (Polynomial Runs)
open WordAlgorithmGrowth (Poly self const)
open Turing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600

structure Control {X : Type} (r : X → ℕ) (u v : X → Message) where
  State : Type
  start : Inhabited State
  table : TM0.Machine Symbol State
  finite : Finite State
  c : ℕ
  k : ℕ
  run : ∀ x, @Runs State start table (u x) (v x) (limit c k (r x))

namespace Control
variable {X : Type} {r : X → ℕ} {u v : X → Message}

theorem exists_of (h : Polynomial r u v) : Nonempty (Control r u v) := by
  obtain ⟨Λ,start,M,fin,c,k,run⟩ := h
  exact ⟨⟨Λ,start,M,fin,c,k,run⟩⟩

def clock (T : Control r u v) := limit T.c T.k

theorem poly (T : Control r u v) : Poly id T.clock := ⟨T.c,T.k,fun _ => le_rfl⟩

theorem runs (T : Control r u v) (x : X) :
    @Runs T.State T.start T.table (u x) (v x) (T.clock (r x)) := T.run x

end Control

section Branch
variable {q s : ℕ}

def activeSteps : Op q s → Bits s → ℕ
  | .gates c w, h => (enabled h c w).length
  | .save _ _, _ => 1

theorem activeSteps_le (a : Op q s) (h : Bits s) : activeSteps a h ≤ a.cost := by
  cases a with
  | gates c w =>
    simp only [activeSteps,enabled,Op.cost]
    split <;> simp
  | save j src => exact le_rfl

def tick (t : Bits s → ℕ) (a : Op q s) (h : Bits s) :=
  t (a.previous h) + activeSteps a h

def branch (P : Program q s) := P.foldl tick (fun _ => 0)

theorem branch_append (P : Program q s) (a : Op q s) (h : Bits s) :
    branch (P ++ [a]) h = branch P (a.previous h) + activeSteps a h := by
  rw [branch,List.foldl_append]
  rfl

theorem branch_le (P : Program q s) (h : Bits s) : branch P h ≤ cost P := by
  induction P using List.reverseRecOn generalizing h with
  | nil => exact le_rfl
  | append_singleton P a ih =>
    rw [branch_append, cost, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    exact Nat.add_le_add (ih _) (activeSteps_le a h)

end Branch

def publicSize (q : Query) := q.round.size

def inspection (c k : ℕ) (q : Query) :=
  (q.encode.take (limit c k q.round.size + 1)).length + (Nat.clog 2 q.round.d + 1)

theorem inspection_poly (c k : ℕ) : Poly publicSize (inspection c k) := by
  have L : Poly publicSize (fun q => limit c k q.round.size) := ⟨c,k,fun _ => le_rfl⟩
  apply ((L.add (const publicSize 1)).add (self publicSize)).mono
  intro q
  apply Nat.add_le_add
  · exact List.length_take_le _ _
  · unfold publicSize GuessCircuitCost.Round.size SimulatorCost.size
    omega

namespace Family
variable (A : Family)

def writer : Control size input (fun x => encode (A.program x)) :=
  Classical.choice (Control.exists_of A.generated.1)

def reader : Control (fun i : Queries A.records => size i.1)
    (fun i => input i.1 ++ List.ofFn i.2) (fun i => A.output i.1 i.2) :=
  Classical.choice (Control.exists_of A.generated.2)

def base (x : A.toSource.Domain) :=
  A.writer.clock (size x) + A.reader.clock (size x) +
    (encode (A.program x)).length + width x + A.records x + (A.program x).length

theorem base_poly : Poly size A.base := by
  have F := fits A.coefficient A.degree
  have U := A.ready.1
  have T := (A.writer.poly.add A.reader.poly).restrict (size (c := A.coefficient) (k := A.degree))
  have I := A.generated.1.length F
  have D := WordAlgorithmJoin.size F U.data
  have R := WordAlgorithmJoin.size F U.records
  have C := WordAlgorithmJoin.size F U.count
  exact ((((T.add I).add D).add R).add C)

def worst (x : A.toSource.Domain) := A.base x + cost (A.program x) + A.cap (size x)

theorem worst_poly : Poly size A.worst :=
  (A.base_poly.add (WordAlgorithmJoin.size (fits _ _) (A.ready.1.src_cost (fits _ _)))).add
    (A.cap_poly.restrict size)

def path (x : A.toSource.Domain) (h : Bits (A.records x)) :=
  A.base x + branch (A.program x) h + (A.output x h).length

theorem path_le (x : A.toSource.Domain) (h : Bits (A.records x)) :
    A.path x h ≤ A.worst x :=
  Nat.add_le_add (Nat.add_le_add_left (branch_le _ _) _) (A.out_le x h)

/-- Inactive queries have no measurement history. -/
abbrev History (q : Query) :=
  ∀ p : Active A.coefficient A.degree q, Bits (A.records ⟨q,p⟩)

def charge (q : Query) (h : A.History q) :=
  inspection A.coefficient A.degree q +
    if p : Active A.coefficient A.degree q then A.path ⟨q,p⟩ (h p) else 0

def time (q : Query) :=
  inspection A.coefficient A.degree q +
    if p : Active A.coefficient A.degree q then A.worst ⟨q,p⟩ else 0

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
    A.charge q h ≤ c*(q.round.size+1)^k := by
  obtain ⟨c,k,t⟩ := A.time_poly
  exact ⟨c,k,fun q h => (A.charge_le q h).trans (t q)⟩

end Family
end
end OwfCommit.AdaptiveVerifier
