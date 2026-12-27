import OwfCommit.Opening.OpeningLiveObserver

/-! A finite stack table emits the saved control field's unary length
followed by the control bits in order. -/
namespace OwfCommit.OpeningMachineFrame

open ClassicalInteraction UniformWordMachine
open NPRowCodec (encodeNat encodeTranscript)

def program : Program :=
  ⟨1,11,#v[.pop 0 4 1 2,.push 1 false 3,.push 1 true 3,.emit true 0,
    .emit false 5,.pop 1 8 6 7,.push 0 false 5,.push 0 true 5,
    .pop 0 11 9 10,.emit false 8,.emit true 8,.halt]⟩

private def state (label : Fin 12) (input saved : Message) : Config program :=
  ⟨label,#v[input,saved]⟩

private theorem start (input : Message) : program.start input = state 0 input [] := by
  congr 1

private theorem emitBits (input : Message) :
    program.eval (2*input.length+2) (state 8 input []) = some ⟨input,2*input.length+2⟩ := by
  induction input with
  | nil => rfl
  | cons b tail ih =>
    have read : program.step (state 8 (b::tail) []) =
        .advance (state (if b then 10 else 9) tail []) none := by cases b <;> rfl
    have emit : program.step (state (if b then 10 else 9) tail []) =
        .advance (state 8 tail []) (some b) := by cases b <;> rfl
    rw [List.length_cons,show 2*(tail.length+1)+2 = 2*tail.length+2+1+1 by omega,
      Program.eval,read]
    change (program.eval (2*tail.length+2+1) _).map (Result.prepend none) = _
    rw [Program.eval,emit]
    change ((program.eval (2*tail.length+2) _).map (Result.prepend (some b))).map (Result.prepend none) = _
    rw [ih]
    rfl

private theorem restore (input saved : Message) :
    program.eval (4*saved.length+2*input.length+3) (state 5 input saved) =
      some ⟨saved.reverse ++ input,4*saved.length+2*input.length+3⟩ := by
  induction saved generalizing input with
  | nil =>
    have read : program.step (state 5 input []) = .advance (state 8 input []) none := rfl
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
    rw [show 2*input.length+3 = 2*input.length+2+1 by omega,Program.eval,read]
    change (program.eval (2*input.length+2) (state 8 input [])).map (Result.prepend none) = _
    rw [emitBits]
    rfl
  | cons b rest ih =>
    have read : program.step (state 5 input (b::rest)) =
        .advance (state (if b then 7 else 6) input rest) none := by cases b <;> rfl
    have push : program.step (state (if b then 7 else 6) input rest) =
        .advance (state 5 (b::input) rest) none := by cases b <;> rfl
    rw [List.length_cons,show 4*(rest.length+1)+2*input.length+3 =
      4*rest.length+2*(b::input).length+3+1+1 by simp only [List.length_cons]; omega,
      Program.eval,read]
    change (program.eval (4*rest.length+2*(b::input).length+3+1) _).map (Result.prepend none) = _
    rw [Program.eval,push]
    change ((program.eval (4*rest.length+2*(b::input).length+3) _).map (Result.prepend none)).map
      (Result.prepend none) = _
    rw [ih]
    simp [Result.prepend,List.reverse_cons,List.append_assoc]

private theorem scan (input saved : Message) :
    program.eval (7*input.length+4*saved.length+5) (state 0 input saved) =
      some ⟨List.replicate input.length true ++ false::(saved.reverse ++ input),
        7*input.length+4*saved.length+5⟩ := by
  induction input generalizing saved with
  | nil =>
    have read : program.step (state 0 [] saved) = .advance (state 4 [] saved) none := rfl
    have mark : program.step (state 4 [] saved) = .advance (state 5 [] saved) (some false) := rfl
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
    rw [show 4*saved.length+5 = 4*saved.length+3+1+1 by omega,Program.eval,read]
    change (program.eval (4*saved.length+3+1) _).map (Result.prepend none) = _
    rw [Program.eval,mark]
    have restored : program.eval (4*saved.length+3) (state 5 [] saved) =
        some ⟨saved.reverse,4*saved.length+3⟩ := by simpa using restore [] saved
    change ((program.eval (4*saved.length+3) _).map (Result.prepend (some false))).map
      (Result.prepend none) = _
    rw [restored]
    simp [Result.prepend]
  | cons b tail ih =>
    have read : program.step (state 0 (b::tail) saved) =
        .advance (state (if b then 2 else 1) tail saved) none := by cases b <;> rfl
    have push : program.step (state (if b then 2 else 1) tail saved) =
        .advance (state 3 tail (b::saved)) none := by cases b <;> rfl
    have emit : program.step (state 3 tail (b::saved)) =
        .advance (state 0 tail (b::saved)) (some true) := rfl
    rw [List.length_cons,show 7*(tail.length+1)+4*saved.length+5 =
      7*tail.length+4*(b::saved).length+5+1+1+1 by simp only [List.length_cons]; omega,
      Program.eval,read]
    change (program.eval (7*tail.length+4*(b::saved).length+5+1+1) _).map (Result.prepend none) = _
    rw [Program.eval,push]
    change ((program.eval (7*tail.length+4*(b::saved).length+5+1) _).map (Result.prepend none)).map
      (Result.prepend none) = _
    rw [Program.eval,emit]
    change (((program.eval (7*tail.length+4*(b::saved).length+5) _).map (Result.prepend (some true))).map
      (Result.prepend none)).map (Result.prepend none) = _
    rw [ih]
    simp [Result.prepend,List.reverse_cons,List.append_assoc,List.replicate_succ]

theorem run (input : Message) :
    program.run (7*input.length+5) input = some ⟨GraphWire.frame input,7*input.length+5⟩ := by
  rw [Program.run,start]
  simpa [GraphWire.frame] using scan input []

def machine (coefficient degree : ℕ) : Machine :=
  ⟨program,7*(coefficient+1),degree⟩

theorem machine_run (coefficient degree n : ℕ) (input : Message)
    (fits : input.length ≤ coefficient*(n+1)^degree) :
    (machine coefficient degree).run n input =
      some ⟨GraphWire.frame input,7*input.length+5⟩ := by
  apply program.run_more_fuel (run input)
  have positive : 1 ≤ (n+1)^degree := Nat.one_le_pow _ _ (by omega)
  change 7*input.length+5 ≤ (7*(coefficient+1))*(n+1)^degree
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  exact (show 7*input.length+5 ≤ 7*(input.length+1) by omega).trans
    (Nat.mul_le_mul_left 7 (Nat.add_le_add fits positive))

def frame (bits : Message) : Message :=
  ((program.run (7*bits.length+5) bits).map Result.output).getD []

@[simp] theorem frame_eq (bits : Message) : frame bits = GraphWire.frame bits := by rw [frame,run]; rfl

open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine

/-- The external sender request uses the finite table for its saved field. -/
def sendBytes (n j : ℕ) (t : Transcript) (c : Message) : Message :=
  false::true::false::(encodeNat j ++ GateStream.unary n ++ encodeTranscript t ++ frame c)

theorem sendBytes_eq (n j : ℕ) (t : Transcript) (c : Message) :
    sendBytes n j t c = (SenderMachine.Query.send n j t c).encode := by
  simp [sendBytes,SenderMachine.Query.encode,OwfCommit.SenderMachine.Query.payload,List.append_assoc]

end OwfCommit.OpeningMachineFrame
