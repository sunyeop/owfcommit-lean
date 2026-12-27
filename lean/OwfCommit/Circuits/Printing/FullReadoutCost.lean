import OwfCommit.Circuits.Printing.FullReadout
import OwfCommit.Circuits.Printing.FixedBitCost

/-!
# Running time with a separate observation tape

Only the public query is clipped. Each observation is charged at its
actual value, with one visit per measured wire, including when the
public window is full. Printing is charged afresh at every call.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input fits)
open CircuitAdaptiveSource (Elapsed ticks ticks_elapsed)
open AdaptiveVerifier (ceiling ceiling_poly dominates)
open CircuitDefer (Queries)
open UniformTuringMachine (Runs)
open WordAlgorithmGrowth (Poly)
open SenderMachine (Query)
open NPRowCodec (encodeNat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3400

namespace Box

open private OwfCommit.PrintedCircuit.Static.Window.Box.tmCost_poly from OwfCommit.Circuits.Printing.BoxCost

variable {q : ℕ → ℕ} (B : Box q) (G : Panel B.circuit)

theorem fullObserver_runs (x : B.Domain) (h : Bits (B.extra x)) :
    @Runs B.observer.State B.observer.start B.observer.table
      (word x ++ List.ofFn h) (B.out x h) (B.observer.clock x.n) :=
  B.observer.runs ⟨x,h⟩

def fullBranchCost (i : Queries B.extra) :=
  B.scan i.1 + tmCost B.encoder i.1 + B.extra i.1 + tmCost B.observer i

theorem fullBranch_poly : Poly (fun i : Queries B.extra => i.1.n) B.fullBranchCost := by
  have E := WordAlgorithmJoin.size (word_fits _ _) B.extra_code
  have T := OwfCommit.PrintedCircuit.Static.Window.Box.tmCost_poly B.encoder (fits _ _)
  have P := (B.scan_poly.add T).add E
  have O := OwfCommit.PrintedCircuit.Static.Window.Box.tmCost_poly
    B.observer (appended_fit (word_fits _ _) E)
  exact (P.restrict (fun i : Queries B.extra => i.1)).add O

def fullActual (x : B.Domain) (h : Bits (B.extra x)) :=
  G.run (word x).length + B.fullBranchCost ⟨x,h⟩

def fullTime (n : ℕ) :=
  G.run (B.count n) + (ceiling B.early_poly n + ceiling B.fullBranch_poly n)

theorem fullTime_poly : Poly id (B.fullTime G) :=
  (G.run_poly.compose (a := B.count) (capacity_poly B.coefficient B.degree)).add
    ((ceiling_poly B.early_poly).add (ceiling_poly B.fullBranch_poly))

/-- A classical request and a measured call may share the same budget
even when their clipped public inputs differ. -/
theorem fullTogether (n : ℕ) (w : Message) (x : B.Domain) (e : x.n = n)
    (h : Bits (B.extra x)) :
    B.earlyCost (B.clip n w) + B.fullActual G x h ≤ B.fullTime G n := by
  subst n
  have A : B.earlyCost (B.clip x.n w) ≤ ceiling B.early_poly x.n :=
    dominates B.early_poly (B.clip x.n w)
  have D : B.fullBranchCost ⟨x,h⟩ ≤ ceiling B.fullBranch_poly x.n :=
    dominates B.fullBranch_poly ⟨x,h⟩
  rw [fullActual,fullTime,show (word x).length = B.count x.n from length x,Nat.add_left_comm]
  exact Nat.add_le_add_left (Nat.add_le_add A D) _

theorem fullFirst_le (n : ℕ) (w : Message) :
    B.earlyCost (B.clip n w) ≤ B.fullTime G n :=
  (Nat.le_add_right _ _).trans (B.fullTogether G n w (B.clip n w) rfl (fun _ => false))

theorem fullActual_le (x : B.Domain) (h : Bits (B.extra x)) :
    B.fullActual G x h ≤ B.fullTime G x.n :=
  (Nat.le_add_left _ _).trans (B.fullTogether G x.n [] x rfl h)

structure FullCost : Prop where
  circuit : ∀ n, G.Bounds n
  bounded : Poly id (B.fullTime G)
  width : ∀ n, Elapsed B.sizer n (ticks B.sizer n)
  early : ∀ n w, Elapsed B.earlyReader (B.clip n w) (ticks B.earlyReader (B.clip n w)) ∧
    B.earlyCost (B.clip n w) ≤ B.fullTime G n
  padded : ∀ x, Elapsed B.encoder x (ticks B.encoder x) ∧ (word x).length = B.count x.n
  measured : ∀ (x : B.Domain) (h : Bits (B.extra x)),
    Elapsed B.observer ⟨x,h⟩ (ticks B.observer ⟨x,h⟩) ∧
    @Runs B.observer.State B.observer.start B.observer.table
      (word x ++ List.ofFn h) (B.out x h) (B.observer.clock x.n) ∧
    B.fullActual G x h ≤ B.fullTime G x.n

theorem fullCost : B.FullCost G :=
  ⟨G.bounds,B.fullTime_poly G,ticks_elapsed B.sizer,
    fun n w => ⟨ticks_elapsed _ _,B.fullFirst_le G n w⟩,
    fun x => ⟨ticks_elapsed _ _,length x⟩,
    fun x h => ⟨ticks_elapsed _ _,B.fullObserver_runs x h,B.fullActual_le G x h⟩⟩

end Box

namespace FixedBit

variable (A : FixedBit) (F : Panel A.first.circuit) (G : Panel A.later.circuit)

def fullSendCharge (n j : ℕ) : Option (A.SendLog n j) → ℕ
  | none => 0
  | some e => A.later.fullActual G (A.later.clip n (Query.send n j e.transcript e.control).encode)
      e.suffix

/-- The preparation output may be discarded. We still charge its full
readout, as well as a basis label lookup and the decision readout. -/
def fullEndCharge (n : ℕ) : Option (A.OpenLog n) → ℕ
  | none => 0
  | some e =>
    let p := (Query.prepare n e.transcript e.control).encode
    let l := (Query.label n e.transcript e.control).encode ++ encodeNat e.index.val
    let d := (Query.read n e.transcript e.control).encode
    A.later.fullActual G (A.later.clip n p) e.prep +
      (A.later.earlyCost (A.later.clip n l) + A.later.fullActual G (A.later.clip n d) e.result)

theorem fullSend_le (n j : ℕ) (s : Option (A.SendLog n j)) :
    A.fullSendCharge G n j s ≤ A.later.fullTime G n := by
  cases s with
  | none => exact Nat.zero_le _
  | some e => exact A.later.fullActual_le G _ e.suffix

theorem fullEnd_le (n : ℕ) (s : Option (A.OpenLog n)) :
    A.fullEndCharge G n s ≤ 2*A.later.fullTime G n := by
  cases s with
  | none => exact Nat.zero_le _
  | some e =>
    rw [two_mul]
    exact Nat.add_le_add (A.later.fullActual_le G _ e.prep)
      (A.later.fullTogether G _ _ _ rfl e.result)

variable (P : BitProtocol)

def fullCharge (n : ℕ) (s : A.Session P n) :=
  A.first.firstCost F n + ((∑ j : Fin (P.rounds n), A.fullSendCharge G n j.val (s.send j)) +
    A.fullEndCharge G n s.opening)

def fullBudget (n : ℕ) := A.first.total F n + (P.rounds n + 2)*A.later.fullTime G n

theorem fullSession (n : ℕ) (s : A.Session P n) :
    A.fullCharge F G P n s ≤ A.fullBudget F G P n := by
  unfold fullCharge fullBudget
  rw [Nat.add_mul]
  refine Nat.add_le_add (Nat.le_add_right ..) (Nat.add_le_add ?_ (A.fullEnd_le G n s.opening))
  calc
    _ ≤ ∑ _ : Fin (P.rounds n), A.later.fullTime G n :=
      Finset.sum_le_sum fun j _ => A.fullSend_le G n j.val (s.send j)
    _ = _ := by simp

theorem fullBudget_poly (p : Poly id P.rounds) : Poly id (A.fullBudget F G P) :=
  (A.first.cost F).bound.add
    ((p.add (WordAlgorithmGrowth.const id 2)).mul (A.later.fullTime_poly G))

structure FullCost : Prop where
  first : A.first.Cost F
  later : A.later.FullCost G
  polynomial : Poly id (A.fullBudget F G P)
  elapsed : ∀ n (s : A.Session P n), A.fullCharge F G P n s ≤ A.fullBudget F G P n

theorem fullCost (p : Poly id P.rounds) : A.FullCost F G P :=
  ⟨A.first.cost F,A.later.fullCost G,A.fullBudget_poly F G P p,A.fullSession F G P⟩

end FixedBit
end
end OwfCommit.PrintedCircuit.Static.Window
