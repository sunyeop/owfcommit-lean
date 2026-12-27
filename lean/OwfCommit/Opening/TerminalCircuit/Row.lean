import OwfCommit.Opening.TerminalCircuit.Cases
import OwfCommit.Opening.TerminalCircuit.Paths

/-! The suffix and both final arms in the same path sum. Paths with
invalid commands and zero Born probability are never divided by their mass. -/
namespace OwfCommit.TerminalCircuitRow

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix ProverInstruments
open NPStreamSource (Frame)
open TerminalCircuitArm (Arm Coord desc)
open TerminalCircuitCases (selected)
open TerminalCircuitSuffix (Output script calls payoff historyWidth)
open CHVBranchTransport (embed)
open NPStreamGraphScore (scoreMean scoreMean_congr)
open SenderMachine (memory width)
open SimulationBranchTree (traces)
open TerminalCircuitPaths (pathScore)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2500

open private OwfCommit.NPStreamDensity.suffix_transcript from OwfCommit.Arguments.Provers.StreamDensity

def dead (p : ℕ) : Arm p where
  q := p
  spare := 0
  flags := 0
  input := Function.Embedding.refl _
  blank _ := by simp
  full := []
  mark _ := fun _ => false
  turn := []
  read := []
  label _ := []
  accept _ _ := false

theorem dead_score (p : ℕ) (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool) (σ : Operator (2^p)) :
    (dead p).score P n t b σ = 0 := by
  rw [Arm.score]
  exact Finset.sum_eq_zero fun _ _ => TerminalCircuitView.View.none _ (fun _ => rfl) _ _ _ _ _

variable {R : Relation} (A : SharedOpeningProgram.Program R) (P : BitProtocol)
    (n : ℕ) (g : Frame Message) {m : ℕ} (s : Fin m) (t : Transcript)

local notation "p" => width A.toHardware n
local notation "U" => SharedOpeningProgram.uniformFamily R
local notation "S" => script A P n g t
local notation "d" => memory A.toHardware n

def arm (o : Output g) (coin : Bits 2) : Arm p :=
  o.elim (dead p) fun y =>
    selected A P n p g.statement g.graph g.repetition y.1 y.2 s g.edge coin

def average (b : Bool) (o : Output g) (σ : Operator d) : ℝ :=
  ∑ coin : Bits 2, (1/4 : ℝ) * (arm A P n g s o coin).score P n t b σ

theorem scale (b : Bool) (o : Output g) (r : ℝ) (σ : Operator d) :
    average A P n g s t b o (r • σ) = r * average A P n g s t b o σ := by
  rw [average,average,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Arm.scale,mul_left_comm]

theorem average_eq (hit : (edgeOrder g.graph.vertices)[s.val]? = some g.edge)
    (outside : g.edge ∉ g.remaining) (b : Bool) (ρ : State d) :
    scoreMean ((S).run (calls P n g) ρ) (fun y => payoff A P n g s b y.1 y.2.density) =
      scoreMean ((S).run (calls P n g) ρ) (fun y => average A P n g s t b y.1 y.2.density) := by
  rw [TerminalCircuitSuffix.law]
  apply scoreMean_congr
  rintro ⟨_ | ⟨rows,c⟩,σ⟩ present
  · simp [payoff,average,arm,dead_score]
  · have eq := OwfCommit.NPStreamDensity.suffix_transcript U A P n g t ρ outside rows c σ present
    simpa only [payoff,average,arm,Option.elim_some,eq] using
      (TerminalCircuitCases.score A P n p g.statement g.graph g.repetition rows c s g.edge hit b σ.density).symm

theorem exact_paths (hit : (edgeOrder g.graph.vertices)[s.val]? = some g.edge)
    (outside : g.edge ∉ g.remaining) (b : Bool) (ρ : State d) :
    scoreMean ((S).run (calls P n g) ρ) (fun y => payoff A P n g s b y.1 y.2.density) =
      ∑ path : (traces (S).plan (calls P n g) []).Path,
        pathScore S (average A P n g s t b) (traces (S).plan (calls P n g) []) ρ.density path :=
  (average_eq A P n g s t hit outside b ρ).trans
    (TerminalCircuitPaths.scores S _ (scale A P n g s t b) _ [] ρ)

end
end OwfCommit.TerminalCircuitRow
