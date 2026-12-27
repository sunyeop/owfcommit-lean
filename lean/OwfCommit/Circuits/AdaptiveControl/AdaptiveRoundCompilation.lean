import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierTree
import OwfCommit.Circuits.AdaptiveControl.AdaptivePathError

/-! The native side of the round compiler consists of the computed adaptive
paths. The physical compiler must implement the routed operations; a local
perturbation is charged once along a path. -/
namespace OwfCommit.AdaptiveRoundCompilation
open ClassicalInteraction GuessCircuitCost Matrix VerifiedSimulation VerifierSimulation
open AdaptivePath AdaptiveVerifierTree MatchedKrausError KrausEquality
open scoped Classical ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] NativePrograms.matchedInstrument Tree.Close Tree.padded Tree.selectedReplacement

variable {N : NativePrograms} (P : BitProtocol) (trees : N.Verifier → (J : Round) → Tree Bool J.d)
  (G : MeasuredSimulator.Generated N)

/-- The physical path error compares rows of the emitted word with products
of per-call operators. Public branch labels are fixed by the native observer.
The address also includes any coin records kept by the emitted circuit. -/
def ByCalls : Prop :=
  ∀ (A : N.Verifier) (c k : ℕ), ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
    Negligible (fun n => ENNReal.ofReal (e n)) ∧
    ∀ (n : ℕ) (X : TrueInput), X.vertices ≤ c*(n+1)^k → ∀ i : Fin (SequentialSoundness.logSquaredRounds n),
      let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
      let T := trees A J
      let C := (G.program A J).circuit (G.valid A J)
      ∃ (addr : T.Path ↪ Fin C.finish.rank) (R : T.Replacement) (a : ℝ), T.Close R a ∧
        a + ‖columns (Tree.padded addr (T.selectedReplacement R true)) - columns (matchedKraus C)‖ ≤ e n

theorem approximates (law : ∀ A (J : Round) (ρ : JointOperator J.d 1),
    (N.matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ = (trees A J).apply true ρ)
    (code : ByCalls trees G) : MatchedColumnSimulator.Approximates P G := by
  intro A c k
  obtain ⟨e,positive,small,fit⟩ := code A c k
  refine ⟨e,positive,small,?_⟩
  intro n X size i
  let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
  let T := trees A J
  let C := (G.program A J).circuit (G.valid A J)
  obtain ⟨addr,R,a,localFit,total⟩ := fit n X size i
  refine ⟨Tree.certificate (T := T) C addr (law A J),?_⟩
  exact (Tree.compiled_error (T := T) R C addr a _ localFit le_rfl).trans total

section Compact
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F) (f : FunctionFamily d)
local notation "wire" => (AdaptiveVerifierProgram.compactPrograms I f).toWire
  (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)
local notation "protocol" => PublicTheorem.protocol I.wire f

def compactTree (A : (wire).Verifier) (J : Round) : Tree Bool J.d := matchedTree A protocol J

theorem compact_accuracy (compiler : MeasuredSimulator.Generated wire)
    (code : ByCalls (compactTree I f) compiler) : MatchedColumnSimulator.Approximates protocol compiler :=
  approximates protocol (compactTree I f) compiler
    (fun A J ρ => by
      rw [AdaptiveVerifierProgram.compact_matched I f A protocol J]
      exact (matchedTree_branch A protocol J true ρ).symm) code
end Compact

end
end OwfCommit.AdaptiveRoundCompilation
