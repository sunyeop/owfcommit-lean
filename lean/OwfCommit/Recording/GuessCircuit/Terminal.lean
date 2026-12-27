import OwfCommit.Recording.GuessCircuit.Shares
import OwfCommit.Recording.GuessCircuit.Read

/-! The verified sender observation executes exactly five measured calls and reproduces the terminal continuation on all inputs. -/
namespace OwfCommit.GuessCircuitTerminal

open ClassicalInteraction Matrix NativeSenderOpening
open MeasuredProgramPlan (Plan eval Bounded)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open SenderMachine (memory width interpreter)
open SenderCircuitPlan (send send_bounded)
open ContinuationTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CompilerTarget TwoPhaseCommitment
open GuessCircuitBody (Body Implements Clean Room cost)
open GuessCircuitShares (check sign pick)
open SenderMemoryReflect (diag)
open GuessCircuitPaths (yes)
open GuessCircuitRead (result)
open SenderCircuitPlan (prepare prepare_bounded)

variable (S : Schedule) (R : PublicStop.Rule) (A : SenderMachine.Program) (n k : ℕ)
    (component : Fin (S.componentsPred n+1)) (t : Transcript) (c : Message)
    (D : Body (width A n))
local notation "P₀" => R.protocol S.copies.protocol
local notation "C₀" => interpreter.circuit P₀ A n

def snapshot (P : BitProtocol) (H : SenderMachine.Program) (m : ℕ) (v : Transcript)
    (w : Message) : OpeningTest :=
  localTest (interpreter.circuit P H m) P m
    ⟨fun _ => false,v,w,(interpreter.circuit P H m).initial⟩

local notation "T₀" => snapshot P₀ A n t c

def Good : Prop :=
  Implements D (check S R n T₀) (diag (sign S n component T₀)) (pick S n component T₀)

def terminal (negate measure : Bool) : Plan Bool (memory A n) k :=
  bind (prepare A n k t c) 1 fun _ =>
    GuessCircuitBody.run D measure (result A n k t c negate)

variable (bound : A.gates.fuel n ≤ k) (budget : cost D ≤ k)

include bound budget in
theorem bounded (clean : Clean D) (negate measure : Bool) :
    Bounded (terminal A n k t c D negate measure) 5 :=
  bounded_bind _ _ _ (prepare_bounded A n k bound t c) fun _ =>
    GuessCircuitBody.bounded D clean budget measure _ (GuessCircuitRead.bounded A n k bound t c negate)

include bound budget in
theorem legal (normal : S.normal n = true) (code : Good S R A n component t c D)
    (tape : Bits ((P₀).receiverCoins n)) (negate measure : Bool) :
    eval (terminal A n k t c D negate measure) 5 [] yes =
      GuessEffect.terminalEffect (C := C₀) S n R negate normal component tape t c measure := by
  let read := result A n k t c negate
  have H : eval read 1 [] yes = OpeningHybrid.effect T₀ negate :=
    GuessCircuitRead.legal P₀ A n k bound t c negate (fun _ => false)
  have M := GuessCircuitBody.evaluate D code (GuessCircuitBody.room D budget) measure read
  rw [H] at M
  have E := M.trans (GuessCircuitShares.corrected S R n normal component T₀ negate measure)
  unfold terminal
  change eval _ (1+4) [] _ = _
  rw [eval_bind]
  let value := eval (GuessCircuitBody.run D measure read) 4 [] yes
  rw [SenderCircuitLaw.prepare_pull P₀ A n k t c value]
  simp only [value,E]
  rfl

end
end OwfCommit.GuessCircuitTerminal
