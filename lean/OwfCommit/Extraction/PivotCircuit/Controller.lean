import OwfCommit.Extraction.PivotCircuit.View
import OwfCommit.Extraction.PivotCircuit.Response

/-! The same classical request drives selection and cleanup. -/
namespace OwfCommit.PivotCircuitController

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open VerifierInputLoad (gatesOf)
open CoherentSimulationStage (ComputesPlan)
open CoherentSimulationAligned (request)
open CoherentSimulationReport (answer)
open PivotCircuitResponse (obs word nextRequest accepts request_eq accepted_eq)
open PivotCircuitView
open PivotCircuitPlan (registered plan)
open SenderMachine (Program)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {A : Program} (P : BitProtocol) (live : ℕ → Transcript → Bool)
  (z : View A)

abbrev j := z.f.offset + 2*z.f.pos
abbrev challenge := InteractiveHashing.encodeRow z.f.pos z.x
abbrev first := obs P A z.f.n (j z) z.f.t z.f.ctrl (slot₀ z)
abbrev initial := gatesOf (some (word A z.f.n (j z) z.f.t z.f.ctrl))
abbrev second := nextRequest A z.f.n (live z.f.n) (j z) z.f.t (challenge z) (first P z)
abbrev score := accepts P A z.f.n (live z.f.n) (j z) z.f.t (challenge z) (first P z) (slot₁ z)

def command := if z.hist.length < 1 then initial z else second P live z

def response : Word :=
  if z.hist.length < 2 then List.ofFn (request (B z) (command P live z))
  else List.ofFn (answer (B z) (score P live z))

def schedule (A : Program) (d : Fields) :=
  plan (registered P A d.n) (live d.n) d.offset d.pos d.w (d.t,d.ctrl)

theorem command_eq :
    gatesOf ((schedule P live A z.f z.x).word z.hist) = command P live z := by
  cases z with
  | mk f x hist extra bound =>
    cases hist with
    | nil => rfl
    | cons v l =>
      exact request_eq P A f.n (live f.n) (f.offset+2*f.pos) f.t f.ctrl
        (InteractiveHashing.encodeRow f.pos x) v l

theorem score_eq (h : z.hist.length = 2) :
    (schedule P live A z.f z.x).accept z.hist = score P live z := by
  obtain ⟨f,x,g,extra,bound⟩ := z
  change g.length = 2 at h
  rcases g with _ | ⟨a,_ | ⟨b,_ | ⟨_,_⟩⟩⟩
  · simp at h
  · simp at h
  · exact accepted_eq P A f.n (live f.n) f.t f.ctrl f.offset f.pos f.w x a b
  · simp at h

theorem ready (M : Machine) (ok : ∀ z : View A, Outputs M (r z) (u z) (response P live z))
    (d : Fields) : ComputesPlan (setup A d) M (schedule P live A d) := by
  constructor
  · intro x h lt
    let z : View A := ⟨d,x,h,[],by rw [List.append_nil]; exact lt.le⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < 2 from lt),← command_eq] at eq
    simp only [u,tape,z,bank,List.append_nil] at eq
    exact eq
  · intro x h lt v
    let z : View A := ⟨d,x,h,[v],by rw [List.length_append,List.length_singleton]; exact lt⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < 2 from lt),← command_eq] at eq
    exact eq
  · intro x h endTime
    let z : View A := ⟨d,x,h,[],by rw [List.append_nil]; exact endTime.le⟩
    have eq := ok z
    rw [response,ite_eq_right (show ¬ z.hist.length < 2 from Nat.not_lt.mpr endTime.ge),
      ← score_eq P live z endTime] at eq
    simp only [u,tape,z,bank,List.append_nil,endTime] at eq
    exact eq

end
end OwfCommit.PivotCircuitController
