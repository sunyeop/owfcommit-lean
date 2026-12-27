import OwfCommit.Simulation.Coherent.Layout
import OwfCommit.Circuits.Wiring.Commands

/-! Compute every wire address of a fixed pattern of used and skipped
segments, with input-dependent lengths and an input-dependent index. -/
namespace OwfCommit.CircuitWiringLayoutMap

open StackProgramCode StackProgramUnary
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmSub
open WordAlgorithmLoop WordAlgorithmTable
open WordAlgorithmSum (testLt)
open GateArithmeticTable (room index)
open VerifierInputList (Commands)
open VerifierInputWalk (Steps)
open GateStream (rawStep)
open CoherentSimulationPlace (Map)
open CircuitWiring (rename)

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r k n a : X → ℕ} {u : X → Word} {f : X → Map}

/-- Position lookup remains available when an instruction routine pairs
its operand index with the original input. -/
def Located (r : X → ℕ) (u : X → Word) (f : X → Map) : Prop :=
  ∀ (Y : Type) (p : Y → X) {v : Y → Word} {i : Y → ℕ},
    Fits (fun y => r (p y)) v →
    Computes (fun y => r (p y)) v (fun y => u (p y)) →
    Computes (fun y => r (p y)) v (digits i) →
    Computes (fun y => r (p y)) v (digits fun y => (f (p y)).pos (i y))

theorem stop : Located r u (fun _ => .stop) := by
  intro Y p v i h U I
  exact I

theorem skip (A : Computes r u (digits a)) (F : Located r u f) :
    Located r u (fun x => .skip (a x) (f x)) := by
  intro Y p v i h U I
  exact plus h (U.seq (A.restrict p)) (F Y p h U I)

theorem use (A : Computes r u (digits a)) (F : Located r u f) :
    Located r u (fun x => .use (a x) (f x)) := by
  intro Y p v i h U I
  have N := U.seq (A.restrict p)
  exact testLt h I N I (plus h N (F Y p h U (minus h I N)))

theorem wire (w : ∀ x, (f x).width = k x) (fit : ∀ x, (f x).span ≤ n x)
    (input : Fits r u) (K : Computes r u (digits k)) (F : Located r u f) :
    Given r u k (fun x i => ones ((f x).wire (w x) (fit x) i).val) := by
  have h := room input K
  exact F (Range k) (fun i : Range k => i.1) h (WordAlgorithmPair.tail h) (index input K)

theorem emit (w : ∀ x, (f x).width = k x) (fit : ∀ x, (f x).span ≤ n x)
    (l : ∀ x, Steps (k x)) (input : Fits r u)
    (K : Computes r u (digits k)) (N : Computes r u (digits n)) (F : Located r u f)
    (L : Commands r u (fun x => (l x).map rawStep)) :
    Commands r u (fun x => (rename ((f x).wire (w x) (fit x)) (l x)).map rawStep) :=
  CircuitWiringCommands.commands (fun x => (f x).wire (w x) (fit x)) l input K N
    (wire w fit input K F) L

end OwfCommit.CircuitWiringLayoutMap
