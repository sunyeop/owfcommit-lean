import OwfCommit.Arguments.Provers.StreamSender
import OwfCommit.Arguments.Provers.StreamSource

/-! A live source report selects the native external send. The classical
frame survives each send with its native control updated. -/
namespace OwfCommit.NPStreamControl

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open PrefixExecution NativeSenderOpening NPStreamSource
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)

local notation "Ctrl" => U.Control A n

private def tagAction {C : Type} {d : ℕ} (Q : Action C d) (f : Frame C) : Action (Frame C) d where
  outcomes := Q.outcomes
  instrument := Q.instrument
  report i := (Q.report i).map fun (m,c) => (m,{ f with control := c })

/-- Invoke the original instrument for the saved graph edge. Its report
changes the native control field of the frame. -/
def send {d : ℕ} (_j : ℕ) (t : Transcript) (f : Frame Ctrl) : Action (Frame Ctrl) d :=
  tagAction (NPStreamSource.send U A P n f t f.control) f

private def tagReport {C : Type} {d : ℕ} (f : Frame C) :
    Option (Message × (C × State d)) → Option (Message × (Frame C × State d)) :=
  Option.map fun (m,c,ρ) => (m,{ f with control := c },ρ)

private theorem send_run {d : ℕ} (j : ℕ) (t : Transcript) (f : Frame Ctrl) (ρ : State d) :
    (send U A P n j t f).run ρ = ((NPStreamSource.send U A P n f t f.control).run ρ).map
      (tagReport f) := by
  rw [Action.run,Action.run,PMF.map_comp]
  let Q : Action Ctrl d := NPStreamSource.send U A P n f t f.control
  change (Q.outcomeLaw ρ).map _ = (Q.outcomeLaw ρ).map _
  apply congrArg (PMF.map · _)
  funext i
  change (((Q.report i).map _).map _) = tagReport f ((Q.report i).map _)
  rcases Q.report i with _ | ⟨m,c⟩ <;> rfl

variable (q : NPPreEdge.Checkpoint U D A n)

local notation "C" => NPPreEdge.edgeCircuit U D A P n q
local notation "f₀" => (fromCheckpoint U D A n q).1

/-- The local alternative to the streaming sender starts with the same
conditional state and the report at this checkpoint. -/
def localSender : Circuit := NPStreamSender.localSender q.state (send U A P n) f₀

local notation "C₊" => localSender U D A P n q

/-- Add the classical frame to a native position. The receiver tape,
transcript and current conditional state are copied into the same fields. -/
def embed (p : Position C P n) : Position C₊ P n :=
  ⟨p.tape,p.transcript,{ f₀ with control := p.control },p.state⟩

variable (live : Transcript → Bool)

private theorem step_eq (j : ℕ) (p : Position C P n) :
    (process C₊ P n live).step j (embed U D A P n q p) =
      ((process C P n live).step j p).map (Option.map (embed U D A P n q)) := by
  let f : Frame Ctrl := { f₀ with control := p.control }
  change ((send U A P n j p.transcript f).run p.state).map _ =
    ((((C).send j p.transcript p.control).run p.state).map _).map _
  rw [send_run]
  have original : NPStreamSource.send U A P n f p.transcript f.control =
      (C).send j p.transcript p.control := rfl
  rw [original,PMF.map_comp,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext out
  rcases out with _ | ⟨word,c,ρ⟩
  · rfl
  · simp [tagReport,Function.comp_apply,reply,exchange,embed,f,apply_ite]

/-- The full terminal PMF is the native run with its live positions
tagged by the frame, including the original abort outcome. -/
theorem run_eq (k : ℕ) :
    (process C₊ P n live).run k = ((process C P n live).run k).map
      (Option.map (embed U D A P n q)) := by
  induction k with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    rfl
  | succ k ih =>
    rw [Process.run,Process.run,ih,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | p
    · simp [Function.comp_apply,Process.advance,PMF.pure_map]
    · exact step_eq U D A P n q live k p

end
end OwfCommit.NPStreamControl
