import V19GuessProofLinear
import V19SendProofLaw

/-! Compile the actual final binary sender observation, including a complementary decision when required. -/
namespace OwfCommit.V19GuessProofRead

open ClassicalInteraction Matrix NativeSenderOpening
open V19FlowProofPlan (Plan eval Bounded)
open V19ResponderProofLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open V19UniformSender (memory width interpreter)
open V19SendProofPlan (send send_bounded)
open V19NativeTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open V19GuessProofPaths (yes)
open V19UniformSender (operation initialized)
open V19SendProofPlan (read fits)
open V19FlowProofLocal (action)
open CompilerTarget
open V19FiniteGateSet (basis)
open V19SendProofLaw (exact_slice)

variable (P : BitProtocol) (A : V19UniformSender.Program) (n k : ℕ) (bound : A.gates.fuel n ≤ k)
    (t : Transcript) (c : Message)
local notation "sender" => interpreter.circuit P A n

include bound in
theorem readout : eval (read A n k t c) 1 [] yes =
    readEffect ((sender).distinguish t c) true := by
  let q := V19UniformSender.Query.read n t c
  let W := (operation A n q).1
  let B := V19MeasuredGateError.kraus (memory A n) (2^W.env) (initialized W).targetColumns
  let flag : Fin (2^W.env) → Bool := ((V19UniformSender.describe P A n).measuredRead t c).flag
  change eval (action k W (fun b => flag (basis W.env b))) 1 [] yes =
    ∑ i, (if flag i = true then B i else 0)ᴴ * (if flag i = true then B i else 0)
  rw [V19FlowProofLocal.apply k W _ (fits A n k bound q),← Equiv.sum_comp (basis W.env)]
  apply Finset.sum_congr rfl
  intro b _
  cases flag (basis W.env b) <;> simp [B,yes,exact_slice,V19FlowProofLocal.block]

def result (negate : Bool) : Plan Bool (memory A n) k :=
  if negate then V19ResponderProofLocal.map (read A n k t c) (!·)
  else read A n k t c

include bound in
theorem bounded (negate : Bool) : Bounded (result A n k t c negate) 1 := by
  have H := V19SendProofPlan.read_bounded A n k bound t c
  cases negate
  · exact H
  · exact bounded_map _ _ _ H

include bound in
theorem legal (negate : Bool) (tape : Bits (P.receiverCoins n)) :
    eval (result A n k t c negate) 1 [] yes =
      OpeningHybrid.effect (localTest sender P n ⟨tape,t,c,(sender).initial⟩) negate := by
  cases negate
  · exact readout P A n k bound t c
  · rw [result,ite_eq_left rfl,V19GuessProofLinear.flip,readout P A n k bound]
    rfl

end
end OwfCommit.V19GuessProofRead
