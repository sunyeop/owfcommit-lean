import OwfCommit.Opening.SenderCircuit.Law
import OwfCommit.Binding.ContinuationTrial

/-! Execute a native sender continuation with exactly one measured call per exchange, including abort branches. -/
namespace OwfCommit.GuessCircuitPrefix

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

open private OwfCommit.ContinuationTrial.destination OwfCommit.ContinuationTrial.outcomeEffect from OwfCommit.Binding.ContinuationTrial

abbrev Place := Option (Transcript × Message)

variable (P : BitProtocol) (A : SenderMachine.Program) (n k : ℕ) (live : Transcript → Bool)
    (tape : Bits (P.receiverCoins n))
local notation "sender" => interpreter.circuit P A n

def step (j : ℕ) : Place → Plan Place (memory A n) k
  | none => constant none
  | some (t,c) => ResponseSamplerLocal.map (send A n k j t c)
      (OwfCommit.ContinuationTrial.destination sender P n live tape t)

def span (offset : ℕ) (a : Place) : ℕ → Plan Place (memory A n) k
  | 0 => constant a
  | len+1 => bind (span offset a len) len (step P A n k live tape (offset+len))

variable (bound : A.gates.fuel n ≤ k)

include bound in
theorem step_bound (j : ℕ) (a : Place) : Bounded (step P A n k live tape j a) 1 := by
  rcases a with _ | ⟨t,c⟩
  · exact bounded_constant 1 none
  · exact bounded_map _ _ _ (send_bounded A n k bound j t c)

include bound in
theorem prefix_bound (offset : ℕ) (a : Place) (len : ℕ) :
    Bounded (span P A n k live tape offset a len) len := by
  induction len with
  | zero => exact bounded_constant 0 a
  | succ l ih =>
    exact bounded_bind _ l _ ih (step_bound P A n k live tape bound (offset+l))

variable {X : Type} (abort : X)
local notation "Reader" => BornRead (C := sender) (P := P) (n := n) (X := X)

def value (B : Reader) (x : X) : Place → Operator (memory A n) :=
  fun a => OwfCommit.ContinuationTrial.outcomeEffect abort B tape a x

include bound in
theorem one (j : ℕ) (a : Place) (B : Reader) (x : X) :
    eval (step P A n k live tape j a) 1 [] (value P A n tape abort B x) =
      value P A n tape abort (B.before abort live j) x a := by
  rcases a with _ | ⟨t,c⟩
  · rw [step,eval_constant]
    rfl
  · rw [step,eval_map,SenderCircuitLaw.send_pull P A n k bound]
    rfl

include bound in
theorem effect (offset : ℕ) (a : Place) (len : ℕ) (B : Reader) (x : X) :
    eval (span P A n k live tape offset a len) len [] (value P A n tape abort B x) =
      value P A n tape abort (B.beforeSuffix abort live offset len) x a := by
  induction len generalizing B with
  | zero => rw [span,eval_constant,BornRead.beforeSuffix]
  | succ len ih =>
    rw [span,eval_bind]
    simp_rw [one P A n k live tape bound]
    exact ih (B.before abort live (offset+len))

end
end OwfCommit.GuessCircuitPrefix
