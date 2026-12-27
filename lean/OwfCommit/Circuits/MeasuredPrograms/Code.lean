import OwfCommit.Circuits.MeasuredPrograms.Events

/-! A uniform decision process at the security scale has one fixed quantum program in the original model. -/
namespace OwfCommit.MeasuredProgramCode

open ClassicalInteraction Matrix FiniteGateSet
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open scoped Classical
open MeasuredProgramPlan (Plan eval)
open MeasuredProgramSpec (Family Specification Compiled average)
open UniformInverter (QuantumCode inputWord)
open PooledInverterSynthesis (Polynomial)
open NormalizationBasis (layout)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open MeasuredProgramEvents (score law)
open StackProgramCompose (Outputs)
open GateStream (decode_encode)

variable {X : Type} {d : ℕ → ℕ} {n p k t c : X → ℕ}
    (x : ∀ i, Bits (d (n i))) (P : Family p k c n)

def word (i : X) := inputWord (n i) (x i)

theorem machine (hd : Polynomial d) (S : Specification n (word (d := d) (n := n) x) t P) :
    ∃ Q : QuantumCode d, ∀ i (f : Option (Bits (n i)) → Bool),
      (((Q.execute (n i) (x i)).map f) true).toReal = score (P i) (t i) f := by
  obtain ⟨L,code,ok⟩ := MeasuredProgramEndpoint.compile S
  obtain ⟨M,run⟩ := GateArithmeticEmit.release S.input code
  let Q : QuantumCode d := ⟨M,layout,.chronological,hd⟩
  refine ⟨Q,fun i f => ?_⟩
  obtain ⟨z,ran,value⟩ := run i
  have h : Q.parsed (n i) (x i) = some (L i) :=
    Q.parsed_of_output _ _ ran (by rw [value]; exact decode_encode _)
  rw [QuantumCode.execute,h]
  exact law (P i) (t i) _ (ok i).2.2.2 f

end

end OwfCommit.MeasuredProgramCode
