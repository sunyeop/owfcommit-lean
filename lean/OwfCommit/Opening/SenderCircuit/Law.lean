import OwfCommit.Opening.SenderCircuit.Plan
import OwfCommit.Recording.ResponseSampler.Link

/-! Each history stores precisely the measured environment index.
Pulling a continuation through a send includes every fine branch,
including the native observer's abort branch. -/
namespace OwfCommit.SenderCircuitLaw

open ClassicalInteraction Matrix
open MeasuredProgramPlan (eval)
open MeasuredProgramLocal (action block)
open SenderCircuitPlan (send prepare read fits)
open SenderMachine (operation memory initialized interpreter)
open HeavyParentInstrument (Program)
open EffectBound (pull)
open ResponseSamplerLink (Live)
open ResponseSamplerEmbed (Realizes)
open FiniteGateSet (basis)
open CoherentSimulationPad (slice)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (P : BitProtocol) (A : SenderMachine.Program) (n k : ℕ)
local notation "C" => interpreter.circuit P A n

theorem exact_slice {d : ℕ} (W : SharedOpening.Word d d) (i : Fin (2^W.env)) :
    MeasuredGateError.kraus d (2^W.env) (initialized W).targetColumns i = slice W i := by
  unfold GateOpening.Initialized.targetColumns
  rw [SenderMachine.initialized_target]
  rfl

theorem prepare_pull (t : Transcript) (c : Message) (E : Operator (C).output) :
    eval (prepare A n k t c) 1 [] (fun _ => E) =
      ∑ i, (((C).prepare t c).kraus i)ᴴ * E * ((C).prepare t c).kraus i := by
  let F : Operator (memory A n) := E
  let W := (operation A n (.prepare n t c)).1
  let B := MeasuredGateError.kraus (memory A n) (2^W.env) (initialized W).targetColumns
  change (∑ i, (slice W i)ᴴ * F * slice W i) = ∑ i, (B i)ᴴ * F * B i
  simp only [B,exact_slice]

variable (bound : A.gates.fuel n ≤ k)
include bound

theorem send_pull (j : ℕ) (t : Transcript) (c : Message)
    (E : Option (Message × Message) → Operator (memory A n)) :
    eval (send A n k j t c) 1 [] E = pull (Program.send ((C).send j t c)) E := by
  let q := SenderMachine.Query.send n j t c
  let W := (operation A n q).1
  let B := MeasuredGateError.kraus (memory A n) (2^W.env) (initialized W).targetColumns
  let report : Fin (2^W.env) → Option (Message × Message) := ((C).send j t c).report
  change eval (action k W (fun b => report (basis W.env b))) 1 [] E =
    ∑ i, ∑ _ : Fin 1, (B i)ᴴ * E (report i) * B i
  rw [MeasuredProgramLocal.apply k W _ (fits A n k bound q),← Equiv.sum_comp (basis W.env)]
  simp only [B,Fintype.sum_unique,exact_slice,MeasuredProgramLocal.block]

theorem live (j : ℕ) (t : Transcript) (c : Message) :
    Live (fun B E => B = E) (fun B E => B = E) id (send A n k j t c) 1
      (Program.send ((C).send j t c)) := by
  intro B E b e h
  have same : B = E := by
    funext x
    cases x with
    | none => exact b.trans e.symm
    | some x => exact h x
  subst B
  exact (send_pull P A n k bound j t c E).symm

theorem realizes (j : ℕ) (t : Transcript) (c : Message) :
    Realizes (Function.Embedding.refl (Fin (memory A n))) (send A n k j t c) 1
      (Program.send ((C).send j t c)) := by
  intro E
  rw [send_pull P A n k bound]
  rfl

end
end OwfCommit.SenderCircuitLaw
