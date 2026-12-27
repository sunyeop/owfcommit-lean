import OwfCommit.Recording.GuessCircuit.Linear
import OwfCommit.Opening.SenderCircuit.Law

/-! Compile the actual final binary sender observation, including a complementary decision when required. -/
namespace OwfCommit.GuessCircuitRead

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

open GuessCircuitPaths (yes)
open SenderMachine (operation initialized)
open SenderCircuitPlan (read fits)
open MeasuredProgramLocal (action)
open CompilerTarget
open FiniteGateSet (basis)
open SenderCircuitLaw (exact_slice)

variable (P : BitProtocol) (A : SenderMachine.Program) (n k : ℕ) (bound : A.gates.fuel n ≤ k)
    (t : Transcript) (c : Message)
local notation "sender" => interpreter.circuit P A n

include bound in
theorem readout : eval (read A n k t c) 1 [] yes =
    readEffect ((sender).distinguish t c) true := by
  let q := SenderMachine.Query.read n t c
  let W := (operation A n q).1
  let B := MeasuredGateError.kraus (memory A n) (2^W.env) (initialized W).targetColumns
  let flag : Fin (2^W.env) → Bool := ((SenderMachine.describe P A n).measuredRead t c).flag
  change eval (action k W (fun b => flag (basis W.env b))) 1 [] yes =
    ∑ i, (if flag i = true then B i else 0)ᴴ * (if flag i = true then B i else 0)
  rw [MeasuredProgramLocal.apply k W _ (fits A n k bound q),← Equiv.sum_comp (basis W.env)]
  apply Finset.sum_congr rfl
  intro b _
  cases flag (basis W.env b) <;> simp [B,yes,exact_slice,MeasuredProgramLocal.block]

def result (negate : Bool) : Plan Bool (memory A n) k :=
  if negate then ResponseSamplerLocal.map (read A n k t c) (!·)
  else read A n k t c

include bound in
theorem bounded (negate : Bool) : Bounded (result A n k t c negate) 1 := by
  have H := SenderCircuitPlan.read_bounded A n k bound t c
  cases negate
  · exact H
  · exact bounded_map _ _ _ H

include bound in
theorem legal (negate : Bool) (tape : Bits (P.receiverCoins n)) :
    eval (result A n k t c negate) 1 [] yes =
      OpeningHybrid.effect (localTest sender P n ⟨tape,t,c,(sender).initial⟩) negate := by
  cases negate
  · exact readout P A n k bound t c
  · rw [result,ite_eq_left rfl,GuessCircuitLinear.flip,readout P A n k bound]
    rfl

end
end OwfCommit.GuessCircuitRead
