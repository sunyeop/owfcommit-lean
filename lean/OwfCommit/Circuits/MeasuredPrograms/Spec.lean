import OwfCommit.Circuits.MeasuredPrograms.Plan
import OwfCommit.Simulation.VerifierInput.Load
import OwfCommit.OneWayness.Normalization.Basis

/-! The input and output interface of an adaptive, finitely generated quantum computation. -/
namespace OwfCommit.MeasuredProgramSpec

open MeasuredProgramPlan
open UniformInverter (PhysicalStep Readout runBlock)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (bytes)
open GateStream (Block encode)
open NormalizationBasis (layout)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Family {X : Type} (p k c v : X → ℕ) := ∀ x, Bits (c x) → Plan (Option (Bits (v x))) (2^(p x)) (k x)

def record {n : ℕ} (o : Option (Bits n)) := o.isSome :: List.ofFn (o.getD (fun _ => false))

variable {X : Type} (r : X → ℕ) (u : X → Word) {p k c v : X → ℕ}
    (t : X → ℕ) (P : Family p k c v)

def Uniform : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {z : Y → Word} (a : Y → X) (coin : ∀ i, Bits (c (a i)))
    (h : ∀ i, List (Bits (k (a i)))), Fits s z → Computes s z (digits fun i => r (a i)) →
    Computes s z (fun i => u (a i)) → Computes s z (fun i => List.ofFn (coin i)) →
    Computes s z (fun i => bytes (h i)) → Computes s z (digits fun i => (h i).length) →
    (∀ i, (h i).length ≤ t (a i)) →
    Commands s z (fun i => gatesOf ((P (a i) (coin i)).word (h i))) ∧
    Computes s z (fun i => record ((P (a i) (coin i)).output (h i)))

structure Specification : Prop where
  input : Fits r u
  scale : Computes r u (digits r)
  memory : Computes r u (digits p)
  width : Computes r u (digits k)
  count : Computes r u (digits t)
  random : Computes r u (digits c)
  output : Computes r u (digits v)
  bounds : ∀ x b, Bounded (P x b) (t x)
  uniform : Uniform r u t P

def average (x : X) (y : Option (Bits (v x))) : ℝ :=
  ((2 : ℝ)^c x)⁻¹ * ∑ b, probability (P x b) (t x) y 0

def Compiled : Prop :=
  ∃ L : X → Block, Computes r u (fun x => encode (L x)) ∧
    ∀ x, (L x).matchPhase = [] ∧ (L x).zeroPhase = [] ∧
      layout.Fits (v x) (L x).qubits ∧ ∀ y,
        (runBlock .chronological layout (v x) (L x) y).toReal = average t P x y

end

end OwfCommit.MeasuredProgramSpec
