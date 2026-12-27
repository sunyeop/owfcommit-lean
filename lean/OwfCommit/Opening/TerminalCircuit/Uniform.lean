import OwfCommit.Opening.TerminalCircuit.Arm
import OwfCommit.Simulation.VerifierInput.List

/-! Uniform generation of the two local words and the marker, opening
label and final predicate, also on dependent pullbacks of the requests. -/
namespace OwfCommit.TerminalCircuitUniform

open WordAlgorithmJoin WordAlgorithmCalc StackProgramCode StackProgramUnary
open VerifierInputList (Commands)
open GateStream (rawStep)
open TerminalCircuitArm (Arm Coord desc)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

structure Generated {X : Type} {p : X → ℕ} (r : X → ℕ) (u : X → Word)
    (a : ∀ i, Arm (p i)) : Prop where
  q : Computes r u (digits fun i => (a i).q)
  spare : Computes r u (digits fun i => (a i).spare)
  flags : Computes r u (digits fun i => (a i).flags)
  full : Commands r u (fun i => (a i).full.map rawStep)
  turn : Commands r u (fun i => (a i).turn.map rawStep)
  read : Commands r u (fun i => (a i).read.map rawStep)
  mark : ∀ {Y : Type} (s : Y → X) {w : Y → Word} (j : ∀ y, Coord (a (s y)).q),
    Fits (r ∘ s) w → Computes (r ∘ s) w (u ∘ s) → Computes (r ∘ s) w (fun y => desc (j y)) →
    Computes (r ∘ s) w (fun y => List.ofFn ((a (s y)).mark (j y)))
  label : ∀ {Y : Type} (s : Y → X) {w : Y → Word} (j : ∀ y, Coord ((a (s y)).q+(a (s y)).spare)),
    Fits (r ∘ s) w → Computes (r ∘ s) w (u ∘ s) → Computes (r ∘ s) w (fun y => desc (j y)) →
    Computes (r ∘ s) w (fun y => (a (s y)).label (j y))
  accept : ∀ {Y : Type} (s : Y → X) {w : Y → Word} (j : ∀ y, Coord ((a (s y)).q+(a (s y)).spare))
    (z : ∀ y, Bits (a (s y)).flags),
    Fits (r ∘ s) w → Computes (r ∘ s) w (u ∘ s) → Computes (r ∘ s) w (fun y => desc (j y)) →
    Computes (r ∘ s) w (fun y => List.ofFn (z y)) →
    Computes (r ∘ s) w (fun y => [(a (s y)).accept (z y) (j y)])

end OwfCommit.TerminalCircuitUniform
