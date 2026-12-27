import OwfCommit.Simulation.MatchedKrausError

/-! Witnesses for approximating the successful forward branch can be given
on the private system. The comparison itself never needs the reference. -/
namespace OwfCommit.MatchedColumnSimulator

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol KrausEquality Matrix
open RewindCircuit VerifiedSimulation VerifierSimulation MatchedKrausError
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false

/-- Each list represents its respective successful branch on matrix units.
The lists use one common index type, independent of the native discarded registers. -/
structure Columns {d : ℕ} (I : Instrument Bool d) (C : Circuit d) where
  labels : ℕ
  native : Fin labels → Operator d
  compiled : Fin labels → Operator d
  native_eq : ∀ i j, privateAction (I.kraus true) (Matrix.single i j 1) =
    privateAction native (Matrix.single i j 1)
  compiled_eq : ∀ i j, privateAction (matchedKraus C) (Matrix.single i j 1) =
    privateAction compiled (Matrix.single i j 1)

variable {A : NativePrograms} (P : BitProtocol) (G : MeasuredSimulator.Generated A)

/-- Uniformly negligible column error suffices on each polynomial graph-size
class. Different rounds may use different discarded registers. -/
def Approximates : Prop :=
  ∀ (V : A.Verifier) (c k : ℕ), ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
      Negligible (fun n => ENNReal.ofReal (e n)) ∧
      ∀ (n : ℕ) (X : TrueInput), X.vertices ≤ c*(n+1)^k → ∀ i : Fin (SequentialSoundness.logSquaredRounds n),
        let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
        ∃ S : Columns (A.matchedInstrument V P n X.vertices X.graph J.d i)
            ((G.program V J).circuit (G.valid V J)),
          ‖columns S.native-columns S.compiled‖ ≤ e n

theorem measured_of_columns (fit : Approximates P G) : MeasuredBranchSimulator.Measured P G := by
  intro V c k
  obtain ⟨e,pos,small,atRound⟩ := fit V c k
  refine ⟨fun n => e n + e n,fun n => add_nonneg (pos n) (pos n),?_,?_⟩
  · exact (small.add small).congr (fun n => (ENNReal.ofReal_add (pos n) (pos n)).symm)
  · intro n X size i J r ρ T positive norm test complement
    obtain ⟨S,err⟩ := atRound n X size i
    have bound := native_tested_gap _ _ S.native S.compiled S.native_eq S.compiled_eq ρ T positive norm test complement
    exact bound.trans (by linarith only [err])

end
end OwfCommit.MatchedColumnSimulator
