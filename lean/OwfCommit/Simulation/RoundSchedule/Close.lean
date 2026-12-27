import OwfCommit.Simulation.RoundSchedule.Calls

/-! The two final slots perform the challenge and the terminal operation.
Only the successful public label matters, so a mismatch need not reset the
retained state. Its projection is identically zero for every reference. -/
namespace OwfCommit.RoundScheduleClose

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptivePath AdaptiveVerifierProgram AdaptiveVerifierTree
open AdaptiveVerifierQuery (Phase Query)
open InputSizedVerifier (reclock)
open VerifierInputEndpoint (loaded observed)
open FiniteGateSet (basis)
open RoundSchedulePlan (Plan pad eval)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open RoundScheduleControl RoundScheduleCalls

variable {P : BitProtocol} {J : Round} (A : Program) (D : Draw P J)

theorem idle (n : ℕ) (H : History J.h) (b : Option Bool) :
    play A D n ⟨entries J.h+2,H,[],b⟩ = .leaf (decide (b.getD false = D.guess)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play]
    simp [command,issue,ih]

theorem last (n : ℕ) (H : History J.h) (b : Option Bool) :
    play A D (n+1) ⟨entries J.h+1,H,[],b⟩ =
      issue A J H (lastPhase D H b) (fun _ => .leaf (decide (b.getD false = D.guess))) := by
  rw [play]
  simp [command,idle]

theorem close (n : ℕ) (H : History J.h) :
    Same (play A D (n+2) ⟨entries J.h,H,[],none⟩)
      (SimulatorCoinsTrial.finish (reclock A J.size) P J D.guess D.perm D.tapes
        (H,H.stopped.isSome)) := by
  rw [play]
  simp only [command,lt_self_iff_false,dite_false,ite_true,last]
  obtain ⟨g,π,t⟩ := D
  cases g <;> cases stopped : H.stopped.isSome <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,SimulatorCoinsTrial.finish,closeRound]
  all_goals
    first
    | rw [issue.eq_1]
      simp only [challengeBit]
    | apply challenges
      intro o
      generalize challengeBit o = b
      rcases b with _ | (_ | _)
  all_goals
    simp only [lastPhase,Draw.message,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
      Option.getD_some,Option.getD_none,Option.isSome_none,Option.isSome_some,decide_true,
      decide_false,RoundScheduleCalls.terminal]
    first | exact mismatch _ | intro r ρ; rfl

end
end OwfCommit.RoundScheduleClose
