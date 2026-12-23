import V19OpeningLiveObserver

/-! Load a native graph operation once, retain its observation input, and
resume the live opening sender after measuring the word's environment. -/
namespace OwfCommit.V19OpeningMachine

open ClassicalInteraction ArgumentReduction ProverInstruments
open V19SharedOpening V19OpeningLiveSend V19UniformWordMachine
open V19NPStreamSource (Frame)
open HonestArgumentCost (Polynomial)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open private OwfCommit.V19SharedOpeningProgram.fromBlock
  OwfCommit.V19SharedOpeningProgram.noGate from V19SharedOpeningProgram

/-- The continuation retains the original observer payload next to the
physical instruction word. Neither field depends on the incoming state. -/
structure Loaded (d : ℕ) where
  word : Word d d
  observeInput : Message

private def refuse (d : ℕ) : Loaded d :=
  ⟨OwfCommit.V19SharedOpeningProgram.noGate d,[false]⟩

def loadLimit (H : V19SharedOpeningProgram.Hardware) (n : ℕ) : ℕ :=
  H.gates.fuel n + 20*(H.gates.fuel n+1)^2

/-- Charge a timeout the whole native clock. A completed call is charged
its actual execution and the metered addressed-word decoder. -/
def load (H : V19SharedOpeningProgram.Hardware) (n d : ℕ)
    (q : V19SharedOpeningProgram.Query) : Loaded d × ℕ :=
  match H.gates.run n q.encode with
  | none => (refuse d,H.gates.fuel n)
  | some out =>
    let parsed := V19GateStream.decodeMetered out.output
    let word := do
      let block ← parsed.1
      let p := Nat.clog 2 d
      if dim : 2^p = d then
        if fit : p ≤ block.qubits then
          some (dim ▸ OwfCommit.V19SharedOpeningProgram.fromBlock p block fit : Word d d)
        else none
      else none
    let loaded := word.elim (refuse d) fun w => ⟨w,true::q.encode⟩
    (loaded,out.steps+parsed.2)

theorem load_word (H : V19SharedOpeningProgram.Hardware) (n d : ℕ)
    (q : V19SharedOpeningProgram.Query) :
    ((load H n d q).1.word,(load H n d q).1.observeInput) =
      V19SharedOpeningProgram.adaptivePhysical H n d q := by
  unfold load V19SharedOpeningProgram.adaptivePhysical V19SharedOpeningProgram.adaptive
  cases ran : H.gates.run n q.encode with
  | none => rfl
  | some out =>
    cases parsed : V19GateStream.decode out.output with
    | none => simp [parsed,refuse]
    | some block =>
      by_cases dim : 2^Nat.clog 2 d = d
      · by_cases fit : Nat.clog 2 d ≤ block.qubits <;> simp [parsed,dim,fit,refuse]
      · simp [parsed,dim,refuse]

theorem load_steps (H : V19SharedOpeningProgram.Hardware) (n d : ℕ)
    (q : V19SharedOpeningProgram.Query) :
    (load H n d q).2 ≤ loadLimit H n := by
  cases ran : H.gates.run n q.encode with
  | none => simp [load,ran,loadLimit]
  | some out =>
    have steps := H.gates.run_bounds ran
    have parse := (V19GateStream.decodeMetered_bound out.output).trans
      (Nat.mul_le_mul_left 20
        (Nat.pow_le_pow_left (Nat.succ_le_succ (steps.1.trans steps.2)) 2))
    simpa [load,ran,loadLimit] using Nat.add_le_add steps.2 parse

theorem load_size (H : V19SharedOpeningProgram.Hardware) (n d : ℕ)
    (q : V19SharedOpeningProgram.Query) :
    let c := (load H n d q).1
    c.word.env + c.word.gates.length ≤ H.gates.fuel n := by
  have same := congrArg Prod.fst (load_word H n d q)
  dsimp only at same ⊢
  rw [same]
  exact V19SharedOpeningProgram.adaptivePhysical_size H n d q

open private OwfCommit.V19NPUniformCosts.poly_const OwfCommit.V19NPUniformCosts.poly_add
  OwfCommit.V19NPUniformCosts.poly_mul OwfCommit.V19NPUniformCosts.poly_pow from V19NPUniformCosts

theorem loadLimit_polynomial (H : V19SharedOpeningProgram.Hardware) :
    Polynomial (loadLimit H) := by
  have clock : Polynomial H.gates.fuel := ⟨H.gates.coefficient,H.gates.degree,fun _ => le_rfl⟩
  exact OwfCommit.V19NPUniformCosts.poly_add clock
    (OwfCommit.V19NPUniformCosts.poly_mul (OwfCommit.V19NPUniformCosts.poly_const 20)
      (OwfCommit.V19NPUniformCosts.poly_pow
        (OwfCommit.V19NPUniformCosts.poly_add clock (OwfCommit.V19NPUniformCosts.poly_const 1)) 2))

/-- A live continuation holds the parsed graph frame across the actual
measurement. It may be reused for every possible bit record of this word. -/
structure Pending (d : ℕ) where
  frame : Frame Message
  loaded : Loaded d

def save (H : V19SharedOpeningProgram.Hardware) (n d : ℕ) (input : Message) :
    Option (Pending d × ℕ) := (command n d input).map fun (frame,q) =>
  let loaded := load H n d q
  (⟨frame,loaded.1⟩,loaded.2)

theorem save_invalid (H : V19SharedOpeningProgram.Hardware) (n d : ℕ) {input : Message}
    (bad : command n d input = none) : save H n d input = none := by simp [save,bad]

theorem save_steps (H : V19SharedOpeningProgram.Hardware) (n d : ℕ) {input : Message}
    {saved : Pending d} {steps : ℕ} (h : save H n d input = some (saved,steps)) :
    steps ≤ loadLimit H n ∧ saved.loaded.word.env + saved.loaded.word.gates.length ≤ H.gates.fuel n := by
  obtain ⟨⟨frame,q⟩,_,same⟩ := Option.map_eq_some_iff.mp h
  change (⟨frame,(load H n d q).1⟩,(load H n d q).2) = (saved,steps) at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  exact ⟨load_steps H n d q,load_size H n d q⟩

namespace Pending

variable {d : ℕ} (pending : Pending d)

/-- Width checking happens before the native observer starts. The observer
receives only the saved native input followed by the actual measured bits. -/
def resume (H : V19SharedOpeningProgram.Hardware) (n : ℕ) (bits : Message) :
    Option (Message × Message) :=
  if bits.length = pending.loaded.word.env then
    (decodeReport (observe (V19SharedOpeningProgram.guarded H.observer) n
      (pending.loaded.observeInput ++ bits)).val).map fun (m,c) =>
      (m,encode n d {pending.frame with control := c})
  else none

theorem resume_wrong_width (H : V19SharedOpeningProgram.Hardware) (n : ℕ) (bits : Message)
    (wrong : bits.length ≠ pending.loaded.word.env) :
    pending.resume H n bits = none := by simp [resume,wrong]

private theorem frame_resize (n d : ℕ) (frame : Frame Message) (c : Message) :
    (encode n d {frame with control := c}).length ≤ (encode n d frame).length + 2*c.length := by
  cases frame
  simp only [encode,graphQuery,V19SharedOpeningProgram.Query.encode,V19NPRowCodec.encode,
    controlCodec,id,List.length_append,List.length_cons,GraphWire.frame_length]
  omega

theorem resume_size (H : V19SharedOpeningProgram.Hardware) (n : ℕ)
    {bits m control : Message} (sent : pending.resume H n bits = some (m,control)) :
    m.length ≤ (V19SharedOpeningProgram.guarded H.observer).fuel n ∧
    control.length ≤ (encode n d {pending.frame with control := []}).length +
      2*(V19SharedOpeningProgram.guarded H.observer).fuel n := by
  unfold resume at sent
  split at sent
  · obtain ⟨⟨sentWord,next⟩,report,same⟩ := Option.map_eq_some_iff.mp sent
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have bound := (decodeReport_length report).trans
      (observe (V19SharedOpeningProgram.guarded H.observer) n (pending.loaded.observeInput ++ bits)).property
    exact ⟨by omega, (frame_resize n d {pending.frame with control := []} next).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (by omega)) _)⟩
  · cases sent

noncomputable def measured (H : V19SharedOpeningProgram.Hardware) (n : ℕ) : Action Message d :=
  pending.loaded.word.record fun i =>
    pending.resume H n (List.ofFn ((V19FiniteGateSet.basis _).symm i))

theorem measured_run (H : V19SharedOpeningProgram.Hardware) (n : ℕ) (ρ : State d) :
    (pending.measured H n).run ρ =
      ((pending.loaded.word.send (V19SharedOpeningProgram.guarded H.observer) n
        pending.loaded.observeInput).run ρ).map
        (Option.map fun (m,c,σ) => (m,encode n d {pending.frame with control := c},σ)) := by
  rw [Action.run,Action.run,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext i
  let Q := pending.loaded.word.send (V19SharedOpeningProgram.guarded H.observer) n pending.loaded.observeInput
  let bits := List.ofFn ((V19FiniteGateSet.basis _).symm i)
  change (pending.resume H n bits).map (fun (m,c) => (m,c,Q.posterior ρ i)) =
    ((Q.report i).map (fun (m,c) => (m,c,Q.posterior ρ i))).map
      (fun (m,c,σ) => (m,encode n d {pending.frame with control := c},σ))
  have width : bits.length = pending.loaded.word.env := List.length_ofFn
  simp only [resume,width,ite_true,Option.map_map]
  rfl

end Pending

noncomputable section

variable {R : Relation} (A : V19SharedOpeningProgram.Program R) (n d : ℕ)

def run (input : Message) (ρ : State d) : PMF (Option (Message × Message × State d)) :=
  (save A.toHardware n d input).elim (PMF.pure none) fun (pending,_) =>
    (pending.measured A.toHardware n).run ρ

/-- A malformed invocation gives the one-outcome refusal instrument. -/
def dispatch (input : Message) : Action Message d :=
  (save A.toHardware n d input).elim ((refuse d).word.record fun _ => none)
    (fun pending => pending.1.measured A.toHardware n)

theorem dispatch_run (input : Message) (ρ : State d) :
    (dispatch A n d input).run ρ = run A n d input ρ := by
  unfold dispatch run
  cases save A.toHardware n d input with
  | none =>
    change (PMF.map (fun _ => none) _) = PMF.pure none
    exact PMF.map_const _ _
  | some p => rfl

theorem run_eq (input : Message) (ρ : State d) : run A n d input ρ = execute A n d input ρ := by
  unfold run save execute
  cases received : command n d input with
  | none => rfl
  | some req =>
    obtain ⟨frame,q⟩ := req
    simp only [Option.map_some,Option.elim_some,Pending.measured_run]
    have same := load_word A.toHardware n d q
    rw [← same]

theorem run_send (j : ℕ) (t : Transcript) (f : Frame Message) (ρ : State d) :
    run A n d (V19UniformSender.Query.send n j t (encode n d f)).encode ρ =
      (V19OpeningLiveObserver.measured A n d j t f).run ρ := by
  rw [run_eq,V19OpeningLiveObserver.measured_run]

end
end OwfCommit.V19OpeningMachine
