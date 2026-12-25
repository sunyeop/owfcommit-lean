import V19FlowProofEvents

/-! A uniform decision process at the security scale has one fixed quantum program in the original model. -/
namespace OwfCommit.V19FlowProofCode

open ClassicalInteraction Matrix V19FiniteGateSet
open V19ScheduleProofPlan (pad)
open V19CoherentProofPad (slice)
open scoped Classical
open V19FlowProofPlan (Plan eval)
open V19FlowProofSpec (Family Specification Compiled average)
open V19UniformInverter (QuantumCode inputWord)
open V19PooledInverterSynthesis (Polynomial)
open V19PadProofBasis (layout)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open V19FlowProofEvents (score law)
open V19StackProofCompose (Outputs)
open V19GateStream (decode_encode)

variable {X : Type} {d : ℕ → ℕ} {n p k t c : X → ℕ}
    (x : ∀ i, Bits (d (n i))) (P : Family p k c n)

def word (i : X) := inputWord (n i) (x i)

theorem machine (hd : Polynomial d) (S : Specification n (word (d := d) (n := n) x) t P) :
    ∃ Q : QuantumCode d, ∀ i (f : Option (Bits (n i)) → Bool),
      (((Q.execute (n i) (x i)).map f) true).toReal = score (P i) (t i) f := by
  obtain ⟨L,code,ok⟩ := V19FlowProofEndpoint.compile S
  obtain ⟨M,run⟩ := V19CircuitProofEmit.release S.input code
  let Q : QuantumCode d := ⟨M,layout,.chronological,hd⟩
  refine ⟨Q,fun i f => ?_⟩
  obtain ⟨z,ran,value⟩ := run i
  have h : Q.parsed (n i) (x i) = some (L i) :=
    Q.parsed_of_output _ _ ran (by rw [value]; exact decode_encode _)
  rw [QuantumCode.execute,h]
  exact law (P i) (t i) _ (ok i).2.2.2 f

end

end OwfCommit.V19FlowProofCode
