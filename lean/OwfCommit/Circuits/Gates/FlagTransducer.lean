import OwfCommit.Machines.UniformWordMachine
import OwfCommit.Circuits.Gates.GateStream

/-! One finite program emits two T gates addressed to a unary input flag.
Optionally, it copies length-independent framed words around the flag phase. -/
namespace OwfCommit.FlagTransducer

open UniformWordMachine GateStream FiniteGateSet SimulatorCost

/-- Stack zero holds the input, and stacks one and two hold the two copies
of the unary flag address. Labels 0–5 load the parameters, 6–10 copy the
first frame, 11–27 emit the match phase, and 28–33 copy the final word. -/
def program : Program := ⟨2, 33, #v[
  .pop 0 33 1 2, .emit false 3, .emit true 0,
  .pop 0 33 6 4, .push 1 true 5, .push 2 true 3,
  .pop 0 7 11 8, .emit false 11, .pop 0 33 9 10, .emit false 6, .emit true 6,
  .emit true 12, .emit false 13, .emit false 14, .emit true 15, .emit false 16,
  .pop 1 18 33 17, .emit true 16, .emit false 19,
  .emit true 20, .emit false 21, .emit false 22, .emit true 23, .emit false 24,
  .pop 2 26 33 25, .emit true 24, .emit false 27, .emit false 28,
  .pop 0 29 31 32, .emit false 33, .pop 0 33 31 32, .emit false 30, .emit true 30, .halt]⟩

def machine : Machine := ⟨program,8,1⟩

def input (q address : ℕ) : List Bool := unary q ++ unary address

/-- Each transmitted forward bit has a marker. The false marker ends the
frame, so inner gate delimiters and opcodes pass through unchanged. -/
def frame : List Bool → List Bool
  | [] => [false]
  | bit :: rest => true :: bit :: frame rest

def framedInput (q address : ℕ) (forward zeroPhase : List Bool) : List Bool :=
  input q address ++ frame forward ++ zeroPhase

private def flagWord (address : ℕ) : List RawStep :=
  [⟨.t address,false⟩, ⟨.t address,false⟩]

def output (q address : ℕ) (forward zeroPhase : List Bool) : List Bool :=
  unary q ++ forward ++ encodeWord (flagWord address) ++ zeroPhase

def rawBlock (q address : ℕ) (forward zeroPhase : List RawStep := []) : RawBlock :=
  ⟨q,forward,flagWord address,zeroPhase⟩

theorem output_encodeRaw (q address : ℕ) (forward zeroPhase : List RawStep) :
    output q address (encodeWord forward) (encodeWord zeroPhase) =
      encodeRaw (rawBlock q address forward zeroPhase) := rfl

def block {q : ℕ} (address : Fin q)
    (forward zeroPhase : List (Step gates (2^q)) := []) : Block :=
  ⟨q,forward,[stepOf (.t address),stepOf (.t address)],zeroPhase⟩

private def cfg (label : Fin 34) (bits a b : List Bool) : Config program :=
  ⟨label,#v[bits,a,b]⟩

private theorem init (bits : List Bool) : program.start bits = cfg 0 bits [] [] := by
  rfl

private def put (word : List Bool) (steps : ℕ) (r : Option Result) : Option Result :=
  r.map (fun tail => ⟨word ++ tail.output, steps+tail.steps⟩)

/-- A finite segment emits the specified word and transfers control to the
specified configuration, before evaluating the caller's continuation. -/
private def Segment (start finish : Config program) (word : List Bool) (steps : ℕ) : Prop :=
  ∀ fuel, program.eval (fuel+steps) start = put word steps (program.eval fuel finish)

private theorem silent {start finish : Config program}
    (h : program.step start = .advance finish none) : Segment start finish [] 1 := by
  intro fuel
  rw [Program.eval,h]
  cases e : program.eval fuel finish <;> simp [e,Result.prepend,put,Nat.add_comm]

private theorem write {start finish : Config program} {bit : Bool}
    (h : program.step start = .advance finish (some bit)) : Segment start finish [bit] 1 := by
  intro fuel
  rw [Program.eval,h]
  cases e : program.eval fuel finish <;> simp [e,Result.prepend,put,Nat.add_comm]

private theorem join {start mid finish : Config program} {a b : List Bool} {k l : ℕ}
    (first : Segment start mid a k) (second : Segment mid finish b l) :
    Segment start finish (a ++ b) (k+l) := by
  intro fuel
  rw [show fuel+(k+l) = fuel+l+k by omega, first, second]
  cases program.eval fuel finish <;> simp [put,List.append_assoc,Nat.add_assoc]

private theorem changeSegment {start finish : Config program} {a b : List Bool} {k l : ℕ}
    (h : Segment start finish a k) (word : a = b) (cost : k = l) : Segment start finish b l := by
  subst b
  subst l
  exact h

private theorem copyQ (q : ℕ) (tail a b : List Bool) :
    Segment (cfg 0 (unary q ++ tail) a b) (cfg 3 tail a b) (unary q) (2*(q+1)) := by
  induction q with
  | zero =>
    exact changeSegment (join (silent (start := cfg 0 (false::tail) a b) (finish := cfg 1 tail a b) rfl)
      (write (finish := cfg 3 tail a b) rfl)) rfl rfl
  | succ q ih =>
    have start : unary (q+1) = true :: unary q := by simp [unary,List.replicate_succ]
    rw [start, List.cons_append]
    exact changeSegment (join (silent (finish := cfg 2 (unary q ++ tail) a b) rfl)
      (join (write rfl) ih)) rfl (by omega)

private theorem copyAddress (address : ℕ) (tail a b : List Bool) :
    Segment (cfg 3 (unary address ++ tail) a b)
      (cfg 6 tail (List.replicate address true ++ a) (List.replicate address true ++ b)) [] (3*address+1) := by
  induction address generalizing a b with
  | zero => exact silent rfl
  | succ address ih =>
    have start : unary (address+1) = true :: unary address := by simp [unary,List.replicate_succ]
    rw [start, List.cons_append]
    have history := join (silent (start := cfg 3 (true::(unary address ++ tail)) a b)
      (finish := cfg 4 (unary address ++ tail) a b) rfl)
      (join (silent (start := cfg 4 (unary address ++ tail) a b)
        (finish := cfg 5 (unary address ++ tail) (true::a) b) rfl)
        (join (silent rfl) (ih (true::a) (true::b))))
    have saved (bits : List Bool) : List.replicate address true ++ true::bits =
        List.replicate (address+1) true ++ bits := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [← saved a, ← saved b]
    exact changeSegment history rfl (by omega)

private theorem copyFrame (word tail a b : List Bool) :
    Segment (cfg 6 (frame word ++ tail) a b) (cfg 11 tail a b) word (3*word.length+1) := by
  induction word with
  | nil => exact silent rfl
  | cons bit rest ih =>
    cases bit
    · exact changeSegment (join (silent (finish := cfg 8 (false :: (frame rest ++ tail)) a b) rfl)
        (join (silent (finish := cfg 9 (frame rest ++ tail) a b) rfl) (join (write rfl) ih))) rfl (by simp; omega)
    · exact changeSegment (join (silent (finish := cfg 8 (true :: (frame rest ++ tail)) a b) rfl)
        (join (silent (finish := cfg 10 (frame rest ++ tail) a b) rfl) (join (write rfl) ih))) rfl (by simp; omega)

private def header : List Bool := [true,false,false,true,false]

private theorem headerFirst (input a b : List Bool) :
    Segment (cfg 11 input a b) (cfg 16 input a b) header 5 := by
  exact join (write (finish := cfg 12 input a b) rfl) (join (write (finish := cfg 13 input a b) rfl)
    (join (write (finish := cfg 14 input a b) rfl) (join (write (finish := cfg 15 input a b) rfl) (write rfl))))

private theorem headerSecond (input b : List Bool) :
    Segment (cfg 19 input [] b) (cfg 24 input [] b) header 5 := by
  exact join (write (finish := cfg 20 input [] b) rfl) (join (write (finish := cfg 21 input [] b) rfl)
    (join (write (finish := cfg 22 input [] b) rfl) (join (write (finish := cfg 23 input [] b) rfl) (write rfl))))

private theorem emitFirst (address : ℕ) (input b : List Bool) :
    Segment (cfg 16 input (List.replicate address true) b) (cfg 19 input [] b) (unary address) (2*(address+1)) := by
  induction address with
  | zero =>
    exact changeSegment (join (silent (start := cfg 16 input [] b) (finish := cfg 18 input [] b) rfl)
      (write (finish := cfg 19 input [] b) rfl)) rfl rfl
  | succ address ih =>
    exact changeSegment (join (silent (finish := cfg 17 input (List.replicate address true) b) rfl)
      (join (write rfl) ih)) (by simp [unary,List.replicate_succ]) (by omega)

private theorem emitSecond (address : ℕ) (input : List Bool) :
    Segment (cfg 24 input [] (List.replicate address true)) (cfg 28 input [] [])
      (unary address ++ [false]) (2*(address+1)+1) := by
  induction address with
  | zero =>
    exact changeSegment (join (silent (start := cfg 24 input [] []) (finish := cfg 26 input [] []) rfl)
      (join (write (finish := cfg 27 input [] []) rfl) (write (finish := cfg 28 input [] []) rfl))) rfl rfl
  | succ address ih =>
    exact changeSegment (join (silent (finish := cfg 25 input [] (List.replicate address true)) rfl)
      (join (write rfl) ih)) (by simp [unary,List.replicate_succ]) (by omega)

private theorem emitMatch (address : ℕ) (input : List Bool) :
    Segment (cfg 11 input (List.replicate address true) (List.replicate address true))
      (cfg 28 input [] []) (encodeWord (flagWord address)) (4*address+15) := by
  apply changeSegment (join (headerFirst input _ _) (join (emitFirst address input _)
    (join (headerSecond input _) (emitSecond address input))))
  · simp [header,flagWord,encodeWord,encodeStep,List.append_assoc]
    rfl
  · omega

private theorem copyZero (word : List Bool) :
    Segment (cfg 30 word [] []) (cfg 33 [] [] []) word (2*word.length+1) := by
  induction word with
  | nil => exact silent rfl
  | cons bit rest ih =>
    cases bit
    · exact changeSegment (join (silent (finish := cfg 31 rest [] []) rfl) (join (write rfl) ih)) rfl (by simp; omega)
    · exact changeSegment (join (silent (finish := cfg 32 rest [] []) rfl) (join (write rfl) ih)) rfl (by simp; omega)

private theorem copyZeroStart (word : List Bool) (nonempty : word ≠ []) :
    Segment (cfg 28 word [] []) (cfg 33 [] [] []) word (2*word.length+1) := by
  cases word with
  | nil => exact (nonempty rfl).elim
  | cons bit rest =>
    cases bit
    · exact changeSegment (join (silent (finish := cfg 31 rest [] []) rfl) (join (write rfl) (copyZero rest))) rfl (by simp; omega)
    · exact changeSegment (join (silent (finish := cfg 32 rest [] []) rfl) (join (write rfl) (copyZero rest))) rfl (by simp; omega)

private theorem finish {inBits word : List Bool} {steps : ℕ}
    (phase : Segment (cfg 0 inBits [] []) (cfg 33 [] [] []) word steps) :
    program.run (steps+1) inBits = some ⟨word, steps+1⟩ := by
  unfold Program.run
  rw [init, show steps+1 = 1+steps by omega, phase 1]
  change put word steps (some ⟨[],1⟩) = _
  simp [put,Nat.add_comm]

def steps (q address : ℕ) : ℕ := 2*q + 7*address + 23

def framedSteps (q address : ℕ) (forward zeroPhase : List Bool) : ℕ :=
  2*q + 7*address + 3*forward.length + 2*zeroPhase.length + 21

theorem run (q address : ℕ) :
    program.run (steps q address) (input q address) = some ⟨output q address [false] [false], steps q address⟩ := by
  have emptyForward (a b : List Bool) : Segment (cfg 6 [] a b) (cfg 11 [] a b) [false] 2 :=
    join (silent (finish := cfg 7 [] a b) rfl) (write rfl)
  have emptyZero : Segment (cfg 28 [] [] []) (cfg 33 [] [] []) [false] 2 :=
    join (silent (finish := cfg 29 [] [] []) rfl) (write rfl)
  have loaded := copyAddress address [] [] []
  simp only [List.append_nil] at loaded
  have phase := join (copyQ q (unary address) [] []) (join loaded
    (join (emptyForward _ _) (join (emitMatch address []) emptyZero)))
  have cost : 2*(q+1)+(3*address+1+(2+(4*address+15+2)))+1 = steps q address := by
    unfold steps
    omega
  simpa only [cost,input,output,List.append_assoc,List.nil_append] using finish phase

theorem runFramed (q address : ℕ) (forward zeroPhase : List Bool) (nonempty : zeroPhase ≠ []) :
    program.run (framedSteps q address forward zeroPhase) (framedInput q address forward zeroPhase) =
      some ⟨output q address forward zeroPhase, framedSteps q address forward zeroPhase⟩ := by
  have loaded := copyAddress address (frame forward ++ zeroPhase) [] []
  simp only [List.append_nil] at loaded
  have phase := join (copyQ q (unary address ++ (frame forward ++ zeroPhase)) [] [])
    (join loaded (join (copyFrame forward zeroPhase _ _)
      (join (emitMatch address zeroPhase) (copyZeroStart zeroPhase nonempty))))
  have cost : 2*(q+1)+(3*address+1+(3*forward.length+1+(4*address+15+(2*zeroPhase.length+1))))+1 =
      framedSteps q address forward zeroPhase := by
    unfold framedSteps
    omega
  simpa only [cost,framedInput,input,output,List.append_assoc,List.nil_append] using finish phase

theorem decode_output {q : ℕ} (address : Fin q) (forward zeroPhase : List (Step gates (2^q))) :
    GateStream.decode (output q address (encodeWord (forward.map rawStep)) (encodeWord (zeroPhase.map rawStep))) =
      some (block address forward zeroPhase) := by
  rw [← decode_encode (block address forward zeroPhase)]
  rfl

theorem decoded {q : ℕ} (address : Fin q) :
    (program.run (steps q address) (input q address)).bind (fun r => GateStream.decode r.output) =
      some (block address) := by
  rw [run]
  exact decode_output address [] []

theorem decodedFramed {q : ℕ} (address : Fin q) (forward zeroPhase : List (Step gates (2^q))) :
    let f := encodeWord (forward.map rawStep)
    let z := encodeWord (zeroPhase.map rawStep)
    (program.run (framedSteps q address f z) (framedInput q address f z)).bind
      (fun r => GateStream.decode r.output) = some (block address forward zeroPhase) := by
  dsimp only
  have nonempty : encodeWord (zeroPhase.map rawStep) ≠ [] := by cases zeroPhase <;> simp [encodeWord]
  rw [runFramed _ _ _ _ nonempty]
  exact decode_output address forward zeroPhase

theorem input_length (q address : ℕ) : (input q address).length = q+address+2 := by
  simp [input,unary]; omega

theorem frame_length (word : List Bool) : (frame word).length = 2*word.length+1 := by
  induction word with
  | nil => decide
  | cons bit rest ih => simp [frame,ih]; omega

theorem machine_run (n q address : ℕ) (fits : (input q address).length ≤ n) :
    machine.run n (input q address) = some ⟨output q address [false] [false], steps q address⟩ := by
  apply program.run_more_fuel (run q address)
  rw [input_length] at fits
  simp [machine,Machine.fuel,steps]
  omega

theorem machine_runFramed (n q address : ℕ) (forward zeroPhase : List Bool)
    (nonempty : zeroPhase ≠ []) (fits : (framedInput q address forward zeroPhase).length ≤ n) :
    machine.run n (framedInput q address forward zeroPhase) =
      some ⟨output q address forward zeroPhase, framedSteps q address forward zeroPhase⟩ := by
  apply program.run_more_fuel (runFramed q address forward zeroPhase nonempty)
  simp only [framedInput,List.length_append,input_length,frame_length] at fits
  simp [machine,Machine.fuel,framedSteps]
  omega

end OwfCommit.FlagTransducer
