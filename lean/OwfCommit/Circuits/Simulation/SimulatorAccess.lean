import OwfCommit.Circuits.Simulation.SimulatorMask
import OwfCommit.Circuits.GateLists.Boolean

/-!
# P-uniform NAND access to a fixed wiring

One total word function handles every valid gate address, including all
time slots in the padding. Its NAND wiring depends on the input length.
The gate address and the public data are ordinary input values.
-/
namespace OwfCommit.CircuitSimulatorMask

open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pair)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmFlush (fits_of_computes)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open FiniteGateSet (Local)
open GateStream (rawStep encodeStep)
open CircuitGates (Circuit place)
open CircuitBoolean (Uniform uniform_iff)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Type} {q t : X → ℕ} {u : X → Word} {C : ∀ x, Circuit (q x)}

theorem extension {v : X → Word} (H : Computes (fun x => (u x).length) u v) :
    ∃ f : Message → Message, Uniform f ∧ ∀ x, f (u x) = v x := by
  obtain ⟨f,F,h⟩ := total H
  exact ⟨f,(uniform_iff f).2 F,h⟩

def UniformAccess (u : X → Word) (C : ∀ x, Circuit (q x)) : Prop :=
  ∃ f : Message → Message, Uniform f ∧ ∀ x (k : Fin (C x).depth) (g : Local (q x)) (b : Bool),
    f (request (u x) k.val g b) = [(C x).enabled k g b]

theorem access {w : ∀ x, Steps (q x)}
    (L : Commands (fun x => (u x).length) u (fun x => (w x).map rawStep)) :
    UniformAccess u (fun x => place (t x) (w x)) := by
  obtain ⟨f,F,H⟩ := placed_lookup (w := w) (t := t) L
  exact ⟨f,(uniform_iff f).2 F,H⟩

theorem UniformAccess.access {r : X → ℕ} (H : UniformAccess u C) : Access r u C := by
  obtain ⟨f,F,h⟩ := H
  intro Y a p v k g b input _ pub index gate
  let w := fun y => request (u (a y)) (k y).val (g y) (b y)
  have code : Computes p v w :=
    WordAlgorithmPair.mk input index (WordAlgorithmSlice.join input pub gate)
  exact (code.seq ((F.computes.restrict w).raise (fits_of_computes code input))).output
    (fun y => h (a y) (k y) (g y) (b y))

theorem Access.uniform (H : Access (fun x => (u x).length) u C) : UniformAccess u C := by
  let Y := Σ x, Fin (C x).depth × Local (q x) × Bool
  let a (y : Y) := y.1
  let k (y : Y) := y.2.1
  let g (y : Y) := y.2.2.1
  let b (y : Y) := y.2.2.2
  let slot (y : Y) := encodeStep ⟨(g y).raw,b y⟩
  let v (y : Y) := request (u (a y)) (k y).val (g y) (b y)
  let p (y : Y) := (v y).length
  have input : Fits p v := self _
  have framed : Fits p (pair (fun y => (k y).val)
      (fun y => joinWords (u (a y)) (slot y))) := input
  have tail := WordAlgorithmPair.tail framed
  obtain ⟨pub,gate⟩ := WordAlgorithmSlice.split (u := u ∘ a) (v := slot)
    (fits_of_computes tail input)
  have read := tail.seq pub
  have can := H a k g b input (fits_of_computes read input) read
    (WordAlgorithmPair.head framed) (tail.seq gate)
  obtain ⟨f,F,ok⟩ := extension (u := v) can
  exact ⟨f,F,fun x i j inv => ok ⟨x,i,j,inv⟩⟩

theorem access_iff : UniformAccess u C ↔ Access (fun x => (u x).length) u C :=
  ⟨UniformAccess.access,Access.uniform⟩

end OwfCommit.CircuitSimulatorMask
