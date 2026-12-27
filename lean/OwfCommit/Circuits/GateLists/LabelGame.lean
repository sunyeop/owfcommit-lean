import OwfCommit.Circuits.GateLists.LabelProjector

/-!
# Collapse-opening challenge with reversible labels

Reuse the sender's actual commit distribution, prepared opening state
and final instrument. The label circuit is run before the challenge,
and its uniform inverse after the challenge. Aborts retain zero mass.
-/
namespace OwfCommit.CircuitLabel.Implementation

open Matrix
open FrontierCircuit (Device)
open NativeSenderOpening (Position localTest endTest test run score_test)
open ProverResponseLaw (prefixWeight)
open OpeningMixture (score)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2700

variable {A : Device} (L : Implementation A) (P : BitProtocol) (n : ℕ)
  (live : Transcript → Bool)
local notation "C" => A.denote.sender n

/-- The input state uses the sender's actual opening channel. -/
def challenge (x : Position C P n) (m : Bool) : Operator (C).output :=
  L.result n x.transcript x.control (memoryBits A n) P m
    (((C).prepare x.transcript x.control).apply x.state.density)

theorem challenge_eq (x : Position C P n) (m : Bool) :
    L.challenge P n x m = (localTest C P n x).challengeState P n m := by
  rw [challenge,L.result_eq,original]
  ext i j : 1
  rw [projected_entry]
  rfl

def endScore (x : Option (Position C P n)) (m : Bool) : ℝ :=
  match x with
  | none => 0
  | some x =>
    let D := (C).distinguish x.transcript x.control
    (NativeSenderOpening.readEffect D true * L.challenge P n x m).trace.re

theorem endScore_eq (x : Option (Position C P n)) (m : Bool) :
    L.endScore P n x m = score (endTest C P n x) P n m := by
  cases x with
  | none =>
    have z : (endTest C P n none).effect = 0 := rfl
    rw [score,z,Matrix.zero_mul,Matrix.trace_zero]
    rfl
  | some x =>
    rw [endScore,L.challenge_eq]
    rfl

def average (m : Bool) : ℝ :=
  let e := NativeSenderOpening.index C P n live
  ∑ i, prefixWeight (run C P n live) e i * L.endScore P n (e i).val m

theorem average_eq (m : Bool) :
    L.average P n live m = score (test C P n live) P n m := by
  rw [score_test]
  simp only [average,L.endScore_eq]

def gap : ℝ := L.average P n live false - L.average P n live true

theorem gap_eq : L.gap P n live = (test C P n live).signedGap P n := by
  rw [gap,L.average_eq,L.average_eq]
  rfl

theorem execution_gap : L.gap P n (fun _ => true) =
    (Device.execution.openingTest P A n).signedGap P n :=
  L.gap_eq P n _

/-- Quantification over compiled label routines leaves the binding
condition unchanged. Each device has a single uniform implementation,
and all its implementations induce the same score at every size. -/
theorem binding_iff :
    CollapseBinding Device.execution P ↔
      ∀ (D : Device) (B : Implementation D),
        Negligible (fun k => ENNReal.ofReal |B.gap P k (fun _ => true)|) := by
  constructor
  · intro h D B
    simp only [B.execution_gap]
    exact h D
  · intro h D
    obtain ⟨B⟩ := implemented D
    simpa only [B.execution_gap] using h D B

end
end OwfCommit.CircuitLabel.Implementation
