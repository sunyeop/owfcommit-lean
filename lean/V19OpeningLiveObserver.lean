import V19OpeningLiveSend

/-! The live wire observer reads the measured register as a fixed-width
bit string and retains the updated frame in the sender report. -/
namespace OwfCommit.V19OpeningLiveObserver
open ClassicalInteraction ArgumentReduction ProverInstruments V19SharedOpening V19OpeningLiveSend
open V19NPStreamSource (Frame)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {R : Relation} (A : V19SharedOpeningProgram.Program R) (n d : ℕ)

private def reframe (f : Frame Message) : Option (Message × Message) → Message
  | none => []
  | some (m,c) => true :: reportFrame m (encode n d {f with control := c})

private theorem decode_reframe (f : Frame Message) (o : Option (Message × Message)) :
    decodeReport (reframe n d f o) = o.map (fun (m,c) => (m,encode n d {f with control := c})) := by
  rcases o with _ | ⟨m,c⟩
  · rfl
  · exact decodeReport_frame m _

def observation (bytes : Message) : Message :=
  match V19UniformSender.Query.parse bytes with
  | none => []
  | some (request,tail) =>
    match command n d request.encode with
    | none => []
    | some (f,q) =>
      let op := V19SharedOpeningProgram.adaptivePhysical A.toHardware n d q
      if tail.length = op.1.env then
        reframe n d f (decodeReport (observe (V19SharedOpeningProgram.guarded A.observer) n (op.2 ++ tail)).val)
      else []

variable (j : ℕ) (t : Transcript) (f : Frame Message)
private abbrev request := V19UniformSender.Query.send n j t (encode n d f)
private abbrev operation := V19SharedOpeningProgram.adaptivePhysical A.toHardware n d (graphQuery n d f t)
local notation "req" => request n d j t f
local notation "op" => operation A n d t f

theorem wrong_width (tail : Message) (wrong : tail.length ≠ (op).1.env) :
    observation A n d ((req).encode ++ tail) = [] := by
  simpa only [observation,V19UniformSender.Query.parse_encode,request,command_send] using
    (ite_eq_right wrong : (if tail.length = (op).1.env then _ else []) = [])

theorem outcome (i : Fin (2^(op).1.env)) :
    decodeReport (observation A n d ((req).encode ++ List.ofFn ((V19FiniteGateSet.basis _).symm i))) =
      (report (V19SharedOpeningProgram.guarded A.observer) n (op).2 i).map
        (fun (m,c) => (m,encode n d {f with control := c})) := by
  simp [observation,request,command_send,operation,report,decode_reframe]

noncomputable section
/-- The quantum command uses the original physical word, and the observer
only receives the actual measured bits after the serialized sender query. -/
def measured : Action Message d := (op).1.record fun i =>
  decodeReport (observation A n d ((req).encode ++ List.ofFn ((V19FiniteGateSet.basis _).symm i)))

theorem measured_run (ρ : State d) :
    (measured A n d j t f).run ρ = execute A n d (req).encode ρ := by
  rw [execute,request,command_send]
  let Q := (op).1.send (V19SharedOpeningProgram.guarded A.observer) n (op).2
  change ((measured A n d j t f).run ρ) = (Q.run ρ).map _
  rw [Action.run,Action.run,PMF.map_comp]
  apply congrArg (PMF.map · (Q.outcomeLaw ρ))
  funext i
  change ((decodeReport _).map (fun (m,c) => (m,c,Q.posterior ρ i))) =
    (Option.map _ ∘ _) i
  rw [outcome]
  cases h : report (V19SharedOpeningProgram.guarded A.observer) n (op).2 i with
  | none =>
    change none = Option.map _ ((Q.report i).map _)
    change none = Option.map _ ((report _ _ _ i).map _)
    rw [h]
    rfl
  | some pair =>
    obtain ⟨m,c⟩ := pair
    change some _ = Option.map _ ((report _ _ _ i).map _)
    rw [h]
    rfl

end
end OwfCommit.V19OpeningLiveObserver
