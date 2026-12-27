import OwfCommit.Circuits.Printing.Box
import OwfCommit.Circuits.Printing.TraceCost
import OwfCommit.Circuits.Adaptive.SourceCost

/-!
# Time for a single fixed-window call

Choose four finite TM0 tables once for the entire family. Charge their
actual transition counts, input and output copies and final halt tests.
The raw request is scanned only up to the window. The quantum charge is
the full panel bound at the padded length, even when the same circuit
could have been cached. The physical suffix is charged on every branch,
including the case where the observer receives a blank replacement.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Box

open AdaptiveSender (Input input fits limit_computes)
open CircuitAdaptiveSource (Elapsed ticks ticks_le ticks_elapsed)
open AdaptiveVerifier (ceiling ceiling_poly dominates)
open CircuitDefer (Queries blank)
open CircuitFeedforward (poly_iff)
open UniformTuringMachine (Runs)
open WordAlgorithmCalc (Fits)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmJoin (digits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3100

section Classical
variable {X : Type} {r : X → ℕ} {u v : X → Message}

def tmCost (T : AdaptiveVerifier.Control r u v) (x : X) :=
  (u x).length + ticks T x + (v x).length + 1

private theorem tmCost_poly (T : AdaptiveVerifier.Control r u v) (F : Fits r u) :
    Poly r (tmCost T) := by
  let _ : Inhabited T.State := T.start
  have I : Poly r (fun x => (u x).length) := F
  have C := T.poly.restrict r
  have A : Poly r (ticks T) := C.mono (ticks_le T)
  have O : Poly r (fun x => (v x).length) := (I.add C).mono (fun x => (T.runs x).length)
  exact ((I.add A).add O).add (const _ 1)

end Classical

variable {q : ℕ → ℕ} (B : Box q) (G : Panel B.circuit)

def sizer : AdaptiveVerifier.Control id (digits id) (digits B.window) :=
  Classical.choice (AdaptiveVerifier.Control.exists_of
    ((poly_iff (WordAlgorithmJoin.fit.mpr (self id))).mpr
      (limit_computes B.coefficient B.degree)))

def encoder : AdaptiveVerifier.Control
    (Input.n (c := B.coefficient) (k := B.degree)) input word :=
  Classical.choice (AdaptiveVerifier.Control.exists_of
    ((poly_iff (fits _ _)).mpr (padded B.coefficient B.degree)))

def earlyReader : AdaptiveVerifier.Control
    (Input.n (c := B.coefficient) (k := B.degree)) input (fun x => B.early x.n x.w) :=
  Classical.choice (AdaptiveVerifier.Control.exists_of B.classical)

def observer : AdaptiveVerifier.Control (fun i : Queries B.extra => i.1.n)
    (appended word B.extra) (fun i => B.out i.1 i.2) :=
  Classical.choice (AdaptiveVerifier.Control.exists_of B.reader)

/-- The observer consumes exactly the physical suffix width in both cases. -/
def visible (x : B.Domain) (h : Bits (B.extra x)) : Bits (B.extra x) :=
  if x.w.length < B.window x.n then h else blank _

theorem saturated (x : B.Domain) (h : Bits (B.extra x)) (full : x.w.length = B.window x.n) :
    B.visible x h = blank _ ∧ B.answer x h = B.out x (blank _) := by
  simp only [visible, answer, full, lt_self_iff_false, ite_false, and_self]

theorem early_runs (n : ℕ) (w : Message) :
    @Runs B.earlyReader.State B.earlyReader.start B.earlyReader.table
      (input (B.clip n w)) (B.first n w) (B.earlyReader.clock n) :=
  B.earlyReader.runs (B.clip n w)

theorem observer_runs (x : B.Domain) (h : Bits (B.extra x)) :
    @Runs B.observer.State B.observer.start B.observer.table
      (word x ++ List.ofFn (B.visible x h)) (B.answer x h) (B.observer.clock x.n) :=
  B.observer.runs ⟨x,B.visible x h⟩

def scan (x : B.Domain) := tmCost B.sizer x.n + (x.w.length+1)

theorem scan_clip (n : ℕ) (w : Message) :
    B.scan (B.clip n w) = tmCost B.sizer n + (min (B.window n) w.length+1) := by
  simp only [scan,clip,List.length_take]

theorem scan_poly : Poly Input.n B.scan := by
  have T := tmCost_poly B.sizer (WordAlgorithmJoin.fit.mpr (self id))
  have W : Poly id B.window := WordAlgorithmJoin.size
    (WordAlgorithmJoin.fit.mpr (self id)) (limit_computes B.coefficient B.degree)
  have S : Poly Input.n (fun x : B.Domain => x.w.length) :=
    (W.restrict Input.n).mono (fun x => x.bound)
  exact (T.restrict Input.n).add (S.add (const _ 1))

def earlyCost (x : B.Domain) := B.scan x + tmCost B.earlyReader x

theorem early_poly : Poly Input.n B.earlyCost :=
  B.scan_poly.add (tmCost_poly B.earlyReader (fits _ _))

/-- In addition to the observer's input copy, charge one visit to each
measured wire to expose its value or to substitute a zero. -/
def branchCost (i : Queries B.extra) :=
  B.scan i.1 + tmCost B.encoder i.1 + B.extra i.1 +
    tmCost B.observer ⟨i.1,B.visible i.1 i.2⟩

theorem branch_poly : Poly (fun i : Queries B.extra => i.1.n) B.branchCost := by
  have E := WordAlgorithmJoin.size (word_fits _ _) B.extra_code
  have P := (B.scan_poly.add (tmCost_poly B.encoder (fits _ _))).add E
  have O := tmCost_poly B.observer (appended_fit (word_fits _ _) E)
  let j (i : Queries B.extra) : Queries B.extra := ⟨i.1,B.visible i.1 i.2⟩
  exact (P.restrict (fun i : Queries B.extra => i.1)).add (O.restrict j)

def actual (x : B.Domain) (h : Bits (B.extra x)) :=
  G.run (word x).length + B.branchCost ⟨x,h⟩

/-- This common bound even permits both calls at the same parameter. -/
def time (n : ℕ) :=
  G.run (B.count n) + (ceiling B.early_poly n + ceiling B.branch_poly n)

theorem time_poly : Poly id (B.time G) :=
  (G.run_poly.compose (a := B.count) (capacity_poly B.coefficient B.degree)).add
    ((ceiling_poly B.early_poly).add (ceiling_poly B.branch_poly))

theorem together (n : ℕ) (w : Message) (x : B.Domain) (e : x.n = n)
    (h : Bits (B.extra x)) :
    B.earlyCost (B.clip n w) + B.actual G x h ≤ B.time G n := by
  subst n
  have A : B.earlyCost (B.clip x.n w) ≤ ceiling B.early_poly x.n :=
    dominates B.early_poly (B.clip x.n w)
  have D : B.branchCost ⟨x,h⟩ ≤ ceiling B.branch_poly x.n :=
    dominates B.branch_poly ⟨x,h⟩
  rw [actual,time,show (word x).length = B.count x.n from length x, Nat.add_left_comm]
  exact Nat.add_le_add_left (Nat.add_le_add A D) _

theorem first_le (n : ℕ) (w : Message) :
    B.earlyCost (B.clip n w) ≤ B.time G n :=
  (Nat.le_add_right _ _).trans (B.together G n w (B.clip n w) rfl (blank _))

theorem actual_le (x : B.Domain) (h : Bits (B.extra x)) :
    B.actual G x h ≤ B.time G x.n :=
  (Nat.le_add_left _ _).trans (B.together G x.n [] x rfl h)

structure Cost : Prop where
  circuit : ∀ n, G.Bounds n
  bounded : Poly id (B.time G)
  width : ∀ n, Elapsed B.sizer n (ticks B.sizer n)
  early : ∀ n w, Elapsed B.earlyReader (B.clip n w) (ticks B.earlyReader (B.clip n w)) ∧
    B.earlyCost (B.clip n w) ≤ B.time G n
  padded : ∀ x, Elapsed B.encoder x (ticks B.encoder x) ∧ (word x).length = B.count x.n
  measured : ∀ (x : B.Domain) (h : Bits (B.extra x)),
    Elapsed B.observer ⟨x,B.visible x h⟩ (ticks B.observer ⟨x,B.visible x h⟩) ∧
    B.out x (B.visible x h) = B.answer x h ∧ B.actual G x h ≤ B.time G x.n

theorem cost : B.Cost G :=
  ⟨G.bounds, B.time_poly G, ticks_elapsed B.sizer,
    fun n w => ⟨ticks_elapsed _ _,B.first_le G n w⟩,
    fun x => ⟨ticks_elapsed _ _,length x⟩,
    fun x h => ⟨ticks_elapsed _ _,rfl,B.actual_le G x h⟩⟩

end
end OwfCommit.PrintedCircuit.Static.Window.Box
