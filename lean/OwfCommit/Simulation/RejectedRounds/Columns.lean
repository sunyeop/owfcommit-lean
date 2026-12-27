import OwfCommit.Simulation.RejectedRounds.Code
import OwfCommit.Simulation.LocalCorrectness.Calls

/-! Reduce the column comparison to supported dimensions and clocks. In the other branch equality follows from the actual program law. -/
namespace OwfCommit.RejectedRoundColumns

open Matrix ClassicalInteraction GuessCircuitCost VerifiedSimulation VerifierSimulation
open AdaptiveVerifierProgram (Program)
open RejectedRoundSession (Supported)
open VerifierScopeWitness (physical preserves)
open RejectedRoundCode (Ready Core program valid)
open LocalSimulation (pathOverlap)
open MatchedColumnSimulator (Columns)
open MatchedKrausError (columns)
open KrausEquality RewindCircuit
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev actual (A : Program) (P : BitProtocol) (J : Round) :=
  InputSizedVerifier.native.matchedInstrument A P J.n J.h J.graph J.d J.i

def Accurate {d : ℕ} (I : Instrument Bool d) (W : PhysicalWorkspace.Program d)
    (h : W.Preserves) (ε : ℝ) :=
  ∃ S : Columns I (W.circuit h), ‖columns S.native - columns S.compiled‖ ≤ ε

theorem exact_of_action {d : ℕ} (I : Instrument Bool d) (W : PhysicalWorkspace.Program d)
    (h : W.Preserves) {ε : ℝ} (pos : 0 ≤ ε)
    (eq : ∀ i j, privateAction (I.kraus true) (Matrix.single i j 1) =
      privateAction (matchedKraus (W.circuit h)) (Matrix.single i j 1)) :
    Accurate I W h ε := by
  let K := matchedKraus (W.circuit h)
  exact ⟨⟨_,K,K,eq,fun _ _ => rfl⟩,by simpa only [sub_self,norm_zero] using pos⟩

theorem from_tree {d : ℕ} (I : Instrument Bool d) (T : AdaptivePath.Tree Bool d)
    (iso : LocalSimulation.LocalIsometries T)
    (law : ∀ ρ : JointOperator d 1, I.branch true ρ = T.apply true ρ)
    (W : PhysicalWorkspace.Program d) (h : W.Preserves)
    (L : AdaptivePathDilation.Layout T) (fit : L.bits + 1 = W.bits)
    {ε : ℝ} (pos : 0 ≤ ε) (ok : ‖1 - pathOverlap T L W fit h‖ ≤ ε^2/2) :
    Accurate I W h ε := by
  obtain ⟨addr,le⟩ := LocalSimulation.overlap_selected T L W fit h iso pos ok
  exact ⟨AdaptivePath.Tree.certificate _ addr law,le⟩

variable {A : Program} (P : BitProtocol) (C : Core A)

def Correct := ∀ x : Ready A, Accurate (actual A P x.val) (C.output x) (C.valid x)
  ((1/2 : ℝ)^x.val.n)

theorem congruent {d : ℕ} {I : Instrument Bool d} {W B : PhysicalWorkspace.Program d}
    {v : W.Preserves} {w : B.Preserves} {ε : ℝ} (eq : W = B) (ok : Accurate I W v ε) :
    Accurate I B w ε := by
  subst B
  exact ok

theorem complete (ok : Correct P C) (J : Round) :
    Accurate (actual A P J) (program C J) (valid C J) ((1/2 : ℝ)^J.n) := by
  by_cases h : Supported A J
  · have eq : program C J = C.output ⟨J,h⟩ := dite_eq_left h
    exact congruent eq.symm (ok ⟨J,h⟩)
  · have eq : program C J = physical J.d := dite_eq_right h
    exact congruent eq.symm (exact_of_action _ _ (preserves _) (by positivity)
      (fun _ _ => RejectedRoundPhysical.agreement A P J h _))

end

end OwfCommit.RejectedRoundColumns
