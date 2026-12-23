import V19VerifierScopeWitness

/-! A literal finite transducer for the inflated verifier's one-Hadamard
forward program and its two phase words. -/
namespace OwfCommit.V19ScopeGenerator

open GuessCircuitCost V19UniformWordMachine
open V19RoundGenerator V19GateStream V19FiniteGateSet
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

private def wireEnd : List Bool := [true,true,false]
private def gateH : List Bool := [true,false,false,false,false]
private def gateT : List Bool := [true,false,false,true,false]
private def gateX (inverse : Bool) : List Bool := [true,false,true,false,inverse]
private def gateCX (inverse : Bool) : List Bool := [true,false,true,true,inverse]

/-- The literals following each copy of the unary private-register width.
The workspace bit has address `p+2`; the comparison flag has address zero. -/
private def chunks : Fin 8 → List Bool := ![
  [true,true,true,false] ++ gateH,
  wireEnd ++ [false] ++ gateT,
  wireEnd ++ gateT,
  wireEnd ++ [false] ++ gateX false,
  wireEnd ++ gateCX false,
  wireEnd ++ [false] ++ gateT ++ [false] ++ gateT ++ [false] ++ gateCX true,
  wireEnd ++ [false] ++ gateX true,
  wireEnd ++ [false]]

private abbrev Label := Fin 276
private abbrev Stack := Fin 4
private def labelOf (stage : Fin 8) (k : Fin 32) : Label :=
  ⟨20 + stage.val * 32 + k.val, by omega⟩

private def following (stage : Fin 8) : Instruction Stack Label :=
  if h : stage.val + 1 < 8 then .jump (labelOf ⟨stage.val+1,h⟩ 0) else .halt

private def outputInstruction (stage : Fin 8) (k : Fin 32) : Instruction Stack Label :=
  let even := stage.val % 2 = 0
  if k.val = 0 then
    .pop (if even then 2 else 3) (labelOf stage 3) (labelOf stage 1) (labelOf stage 1)
  else if k.val = 1 then
    .push (if even then 3 else 2) true (labelOf stage 2)
  else if k.val = 2 then
    .emit true (labelOf stage 0)
  else match (chunks stage)[k.val-3]? with
    | none => following stage
    | some b => if h : k.val+1 < 32 then .emit b (labelOf stage ⟨k.val+1,h⟩) else .halt

/-- Input stack 0, field-length stack 1, and alternating output stacks 2 and 3. -/
private def instruction (i : Label) : Instruction Stack Label :=
  match i.val with
  | 0 => .pop 0 0 2 1
  | 1 => .push 1 true 0
  | 2 => .pop 1 4 3 3
  | 3 => .pop 0 0 2 2
  | 4 => .pop 0 4 6 5
  | 5 => .push 1 true 4
  | 6 => .pop 1 8 7 7
  | 7 => .pop 0 0 6 6
  | 8 => .pop 0 0 10 9
  | 9 => .push 1 true 8
  | 10 => .pop 1 20 11 11
  | 11 => .pop 0 0 12 12
  | 12 => .pop 1 20 13 13
  | 13 => .pop 0 0 14 15
  | 14 => .push 2 true 12
  | 15 => .push 2 true 16
  | 16 => .pop 1 19 17 17
  | 17 => .pop 0 0 18 18
  | 18 => .push 2 true 16
  | 19 => .push 2 true 20
  | _ => outputInstruction ⟨(i.val-20)/32, by omega⟩ ⟨(i.val-20)%32, Nat.mod_lt _ (by decide)⟩

def program : Program := ⟨3,275,Vector.ofFn instruction⟩

def machine : Machine := ⟨program,128,2⟩

private def cfg (i : Label) (input budget a b : List Bool) : Config program :=
  ⟨i,#v[input,budget,a,b]⟩

private def markers (n : ℕ) : List Bool := List.replicate n true

/-- A checked run prefix, with exact emission order and instruction count. -/
private inductive Travels :
    Config program → List Bool → ℕ → Config program → Prop where
  | here (s) : Travels s [] 0 s
  | advance (h : program.step s = .advance t b) (rest : Travels t w n u) :
      Travels s (b.elim w (· :: w)) (n+1) u

private theorem Travels.then' {s t u w v n m} (first : Travels s w n t)
    (after : Travels t v m u) : Travels s (w++v) (m+n) u := by
  induction first with
  | here => exact after
  | @advance s t b w n _ step rest ih =>
    cases b <;> exact .advance step (ih after)

private theorem Travels.one (h : program.step s = .advance t b) :
    Travels s (b.toList) 1 t := by cases b <;> exact .advance h (.here _)

private theorem Travels.result {s t w n} (travel : Travels s w n t)
    (stop : program.step t = .halt) : program.eval (n+1) s = some ⟨w,n+1⟩ := by
  induction travel with
  | here => simp [Program.eval,stop]
  | advance step _ ih =>
    rw [Program.eval,step]
    dsimp only
    rw [ih stop]
    rfl

private theorem Travels.continueEval {s t w n} (travel : Travels s w n t) {fuel v cost}
    (after : program.eval fuel t = some ⟨v,cost⟩) :
    program.eval (fuel+n) s = some ⟨w++v,cost+n⟩ := by
  induction travel with
  | here => exact after
  | advance step _ ih =>
    rw [Nat.add_succ,Program.eval,step]
    dsimp only
    rw [ih after]
    cases ‹Option Bool› <;> rfl

private theorem step_lookup (i : Label) (input budget a b : List Bool) :
    program.step (cfg i input budget a b) =
      match instruction i with
      | .halt => .halt
      | .jump next => .advance (cfg next input budget a b) none
      | .push stack bit next =>
        .advance ⟨next, (cfg i input budget a b).cells.set stack.val
          (bit :: (cfg i input budget a b).cells[stack.val]'stack.isLt) stack.isLt⟩ none
      | .pop stack empty zero one =>
        match (cfg i input budget a b).cells[stack.val]'stack.isLt with
        | [] => .advance (cfg empty input budget a b) none
        | bit :: rest => .advance ⟨if bit then one else zero,
          (cfg i input budget a b).cells.set stack.val rest stack.isLt⟩ none
      | .emit bit next => .advance (cfg next input budget a b) (some bit) := by
  unfold Program.step
  have look : program.table[(cfg i input budget a b).label.val] = instruction i := by
    simp [program,cfg,Fin.eta]
  rw [look]
  cases instruction i <;> rfl

private theorem instruction_output (stage : Fin 8) (k : Fin 32) :
    instruction (labelOf stage k) = outputInstruction stage k := by
  have base : (labelOf stage k).val = 20 + stage.val*32+k.val := rfl
  have low : 20 ≤ (labelOf stage k).val := by omega
  unfold instruction
  split <;> first | omega | skip
  congr 1 <;> apply Fin.ext <;> simp only [base] <;> omega

private def frame (f : Fin 3) (i : Fin 4) : Label := ⟨4*f.val+i.val,by omega⟩

private theorem readHeader (f : Fin 3) (w : ℕ) (tail budget : List Bool) :
    Travels (cfg (frame f 0) (markers w ++ false :: tail) budget [] []) [] (2*w+1)
      (cfg (frame f 2) tail (markers w ++ budget) [] []) := by
  induction w generalizing budget with
  | zero =>
    refine .advance (b := none) ?_ (.here _)
    fin_cases f <;> rfl
  | succ w ih =>
    have walk := ih (true :: budget)
    have eq : markers w ++ true :: budget = markers (w+1) ++ budget := by
      simp [markers,List.replicate_add,List.append_assoc]
    rw [eq] at walk
    rw [show 2*(w+1)+1 = (2*w+1)+1+1 by omega]
    refine .advance (b := none) (t := cfg (frame f 1) (markers w ++ false::tail) budget [] []) ?_
      (.advance (b := none) ?_ walk)
    · fin_cases f <;> rfl
    · fin_cases f <;> rfl

private theorem skipPayload (f : Fin 2) (payload tail : List Bool) :
    Travels (cfg (frame (Fin.castLE (by decide) f) 2) (payload++tail) (markers payload.length) [] [])
      [] (2*payload.length+1) (cfg (frame f.succ 0) tail [] [] []) := by
  induction payload with
  | nil =>
    refine .advance (b := none) ?_ (.here _)
    fin_cases f <;> rfl
  | cons bit payload ih =>
    rw [List.length_cons,show 2*(payload.length+1)+1 = (2*payload.length+1)+1+1 by omega]
    refine .advance (b := none)
      (t := cfg (frame (Fin.castLE (by decide) f) 3) (bit::payload++tail) (markers payload.length) [] [])
      ?_ (.advance (b := none) ?_ ih)
    · fin_cases f <;> rfl
    · fin_cases f <;> cases bit <;> rfl

private def scanLabel (seen : Bool) : Label := if seen then 16 else 12

private theorem scanBit (seen bit : Bool) (input budget width : List Bool) :
    Travels (cfg (scanLabel seen) (bit::input) (true::budget) width []) [] 3
      (cfg (scanLabel (seen || bit)) input budget (true::width) []) := by
  refine .advance (b := none) (t := cfg (if seen then 17 else 13) (bit::input) budget width []) ?_
    (.advance (b := none) (t := cfg (if seen then 18 else if bit then 15 else 14) input budget width []) ?_
      (.advance (b := none) ?_ (.here _)))
  all_goals cases seen <;> cases bit <;> rfl

private theorem scanDigits (seen : Bool) (digits tail acc : List Bool) :
    ∃ n, n ≤ 3*digits.length+2 ∧
      Travels (cfg (scanLabel seen) (digits++tail) (markers digits.length) acc []) [] n
        (cfg 20 tail [] (markers (digits.length + if seen || digits.contains true then 1 else 0) ++ acc) []) := by
  induction digits generalizing acc seen with
  | nil =>
    cases seen
    · exact ⟨1,by decide,.advance (b := none) rfl (.here _)⟩
    · exact ⟨2,by decide,.advance (b := none) rfl (.advance (b := none) rfl (.here _))⟩
  | cons bit digits ih =>
    obtain ⟨n,bound,walk⟩ := ih (seen || bit) (true::acc)
    have eq : markers (digits.length + if seen || bit || digits.contains true then 1 else 0) ++ true :: acc =
        markers ((bit::digits).length + if seen || (bit::digits).contains true then 1 else 0) ++ acc := by
      have len : digits.length + (if seen || bit || digits.contains true then 1 else 0) + 1 =
          (bit::digits).length + (if seen || (bit::digits).contains true then 1 else 0) := by
        simp only [List.length_cons,List.contains_cons,Bool.or_assoc]
        cases seen <;> cases bit <;> simp [Nat.add_right_comm]
      rw [← len,show true :: acc = markers 1 ++ acc from rfl,← List.append_assoc]
      simp only [markers,← List.replicate_add]
    rw [eq] at walk
    refine ⟨n+3,by simp only [List.length_cons]; omega,?_⟩
    exact (scanBit seen bit (digits++tail) (markers digits.length) acc).then' walk

private theorem readDimension (digits tail : List Bool) :
    ∃ n, n ≤ 3*digits.length+4 ∧
      Travels (cfg 10 (digits++tail) (markers digits.length) [] []) [] n
        (cfg 20 tail [] (markers (digits.length - 1 + if (digits.drop 1).contains true then 1 else 0)) []) := by
  cases digits with
  | nil => exact ⟨1,by decide,.advance (b := none) rfl (.here _)⟩
  | cons lead rest =>
    obtain ⟨n,bound,walk⟩ := scanDigits false rest tail []
    simp only [Bool.false_or,List.append_nil] at walk
    refine ⟨n+1+1,by simp only [List.length_cons]; omega,
      .advance (b := none) (t := cfg 11 (lead::rest ++tail) (markers rest.length) [] []) rfl
        (.advance (b := none) ?_ walk)⟩
    cases lead <;> rfl

private def outCfg (stage : Fin 8) (k : Fin 32) (input a b : List Bool) : Config program :=
  if stage.val % 2 = 0 then cfg (labelOf stage k) input [] a b
  else cfg (labelOf stage k) input [] b a

private theorem out_read_empty (s : Fin 8) (input other : List Bool) :
    program.step (outCfg s 0 input [] other) = .advance (outCfg s 3 input [] other) none := by
  by_cases even : s.val % 2 = 0 <;>
    simp only [outCfg,even,ite_true,ite_false,step_lookup,instruction_output,outputInstruction] <;>
    rfl

private theorem out_read (s : Fin 8) (input count other : List Bool) :
    program.step (outCfg s 0 input (true::count) other) = .advance (outCfg s 1 input count other) none := by
  by_cases even : s.val % 2 = 0 <;>
    simp only [outCfg,even,ite_true,ite_false,step_lookup,instruction_output,outputInstruction] <;>
    rfl

private theorem out_move (s : Fin 8) (input count other : List Bool) :
    program.step (outCfg s 1 input count other) = .advance (outCfg s 2 input count (true::other)) none := by
  by_cases even : s.val % 2 = 0 <;>
    simp only [outCfg,even,ite_true,ite_false,step_lookup,instruction_output,outputInstruction] <;>
    rfl

private theorem out_write (s : Fin 8) (input count other : List Bool) :
    program.step (outCfg s 2 input count other) = .advance (outCfg s 0 input count other) (some true) := by
  by_cases even : s.val % 2 = 0 <;>
    simp only [outCfg,even,ite_true,ite_false,step_lookup,instruction_output,outputInstruction] <;>
    rfl

private theorem outWidth (s : Fin 8) (n : ℕ) (input other : List Bool) :
    Travels (outCfg s 0 input (markers n) other) (markers n) (3*n+1)
      (outCfg s 3 input [] (markers n++other)) := by
  induction n generalizing other with
  | zero => exact .advance (out_read_empty _ _ _) (.here _)
  | succ n ih =>
    have walk := ih (true::other)
    have eq : markers n ++ true :: other = markers (n+1) ++ other := by
      simp [markers,List.replicate_add,List.append_assoc]
    rw [eq] at walk
    rw [show 3*(n+1)+1 = (3*n+1)+1+1+1 by omega]
    exact .advance (out_read _ _ _ _) (.advance (out_move _ _ _ _) (.advance (out_write _ _ _ _) walk))

private theorem chunkSize (s : Fin 8) : (chunks s).length + 3 < 32 := by
  fin_cases s <;> decide

private def body (s : Fin 8) (k : ℕ) (h : k ≤ (chunks s).length) : Fin 32 :=
  ⟨3+k,by have := chunkSize s; omega⟩

private theorem bodyInstruction (s : Fin 8) (k : ℕ) (h : k ≤ (chunks s).length) :
    outputInstruction s (body s k h) =
      match (chunks s)[k]? with
      | none => following s
      | some b => if next : 3+k+1 < 32 then .emit b (labelOf s ⟨3+k+1,next⟩) else .halt := by
  unfold outputInstruction
  simp only [body,show 3+k ≠ 0 by omega,show 3+k ≠ 1 by omega,show 3+k ≠ 2 by omega,
    ite_false,show 3+k-3 = k by omega]
  cases (chunks s)[k]? <;> rfl

private theorem outLiterals (s : Fin 8) (pre rest : List Bool) (parts : chunks s = pre++rest)
    (input a b : List Bool) :
    Travels (outCfg s (body s pre.length (by simp [parts])) input a b) rest rest.length
      (outCfg s (body s (chunks s).length le_rfl) input a b) := by
  induction rest generalizing pre with
  | nil =>
    have len : pre.length = (chunks s).length := by simp [parts]
    have same : body s pre.length (by simp [parts]) = body s (chunks s).length le_rfl := Fin.ext (by simp [body,len])
    rw [same]
    exact .here _
  | cons bit rest ih =>
    have more : (chunks s)[pre.length]? = some bit := by simp [parts]
    have part : chunks s = (pre++[bit])++rest := by simpa [List.append_assoc] using parts
    have walk := ih (pre++[bit]) part
    have lt : 3+pre.length+1 < 32 := by
      have size := chunkSize s
      simp only [parts,List.length_append,List.length_cons] at size
      omega
    have step : program.step (outCfg s (body s pre.length (by simp [parts])) input a b) =
        .advance (outCfg s (body s (pre++[bit]).length (by simp [part])) input a b) (some bit) := by
      have same : (⟨3+pre.length+1,lt⟩ : Fin 32) = body s (pre++[bit]).length (by simp [part]) :=
        Fin.ext (by simp [body,Nat.add_assoc])
      by_cases even : s.val % 2 = 0 <;>
        simp only [outCfg,even,ite_true,ite_false,step_lookup,instruction_output,bodyInstruction,more,lt,
          dite_eq_left,same]
    exact .advance step walk

private theorem outEnd (s : Fin 8) (input a b : List Bool) :
    program.step (outCfg s (body s (chunks s).length le_rfl) input a b) =
      if next : s.val+1 < 8 then .advance (outCfg ⟨s.val+1,next⟩ 0 input b a) none else .halt := by
  have even : (s.val+1)%2 = 0 ↔ ¬ s.val%2 = 0 := by omega
  by_cases next : s.val+1 < 8 <;> by_cases parity : s.val % 2 = 0 <;>
    simp [outCfg,parity,step_lookup,instruction_output,bodyInstruction,following,next,even]

private theorem outChunk (s : Fin 8) (n : ℕ) (input : List Bool) :
    Travels (outCfg s 0 input (markers n) []) (markers n++chunks s) ((chunks s).length+(3*n+1))
      (outCfg s (body s (chunks s).length le_rfl) input [] (markers n)) := by
  have width := outWidth s n input []
  rw [List.append_nil] at width
  exact width.then' (outLiterals s [] (chunks s) (by simp) input [] (markers n))

private def wireOutput (n : ℕ) (start : ℕ) : List Bool :=
  ((List.finRange 8).drop start).flatMap (fun s => markers n ++ chunks s)

private theorem wireOutput_step (n : ℕ) (s : Fin 8) :
    wireOutput n s.val = (markers n ++ chunks s) ++ wireOutput n (s.val+1) := by
  have h := (List.drop_eq_getElem_cons (l := List.finRange 8) (i := s.val) (by simp)).symm
  simp only [List.getElem_finRange] at h
  unfold wireOutput
  rw [← h]
  rfl

private theorem outEval (s : Fin 8) (n : ℕ) (input : List Bool) :
    ∃ t ≤ (8-s.val)*(3*n+33),
      program.eval t (outCfg s 0 input (markers n) []) = some ⟨wireOutput n s.val,t⟩ := by
  have first := outChunk s n input
  by_cases next : s.val+1 < 8
  · obtain ⟨t,upper,evalNext⟩ := outEval ⟨s.val+1,next⟩ n input
    change t ≤ (8-(s.val+1))*(3*n+33) at upper
    have j : program.step (outCfg s (body s (chunks s).length le_rfl) input [] (markers n)) =
        .advance (outCfg ⟨s.val+1,next⟩ 0 input (markers n) []) none := by
      simp only [outEnd,dite_eq_left next]
    have suf : program.eval (t+1) (outCfg s (body s (chunks s).length le_rfl) input [] (markers n)) =
        some ⟨wireOutput n (s.val+1),t+1⟩ := by
      rw [Program.eval,j]
      dsimp only
      rw [evalNext]
      rfl
    have result := first.continueEval suf
    refine ⟨t+1+((chunks s).length+(3*n+1)),?_,?_⟩
    · have len := chunkSize s
      have splitCost : (8-s.val)*(3*n+33) = (8-(s.val+1))*(3*n+33)+(3*n+33) := by
        rw [show 8-s.val = (8-(s.val+1))+1 by omega,Nat.add_mul,one_mul]
      omega
    · simpa only [wireOutput_step n s] using result
  · have halt : program.step (outCfg s (body s (chunks s).length le_rfl) input [] (markers n)) = .halt := by
      simp only [outEnd,dite_eq_right next]
    have finish := first.result halt
    refine ⟨(chunks s).length+(3*n+1)+1,?_,?_⟩
    · have len := chunkSize s
      have width : 8-s.val = 1 := by omega
      rw [width,one_mul]
      omega
    · have nil : wireOutput n (s.val+1) = [] := by
        have len : (List.finRange 8).length ≤ s.val+1 := by simp; omega
        simp [wireOutput,List.drop_of_length_le len]
      rw [wireOutput_step n s,nil,List.append_nil]
      exact finish
termination_by 8-s.val
decreasing_by omega

open private OwfCommit.V19NPRowCodec.natBits OwfCommit.V19NPRowCodec.natBits_length
  OwfCommit.V19NPRowCodec.unary from V19NPRowCodec

private theorem digitNonzero (k x : ℕ) (fit : x < 2^k) :
    (OwfCommit.V19NPRowCodec.natBits k x).contains true = decide (x ≠ 0) := by
  induction k generalizing x with
  | zero =>
    have zero : x = 0 := by simpa using fit
    simp [zero,OwfCommit.V19NPRowCodec.natBits]
  | succ k ih =>
    rw [OwfCommit.V19NPRowCodec.natBits,List.contains_cons,ih _ (Nat.mod_lt _ (by positivity))]
    by_cases low : x < 2^k
    · simp [Nat.not_le_of_lt low,Nat.mod_eq_of_lt low]
    · have ne : x ≠ 0 := by
        have p : 0 < 2^k := by positivity
        omega
      simp [Nat.le_of_not_gt low,ne]

private def digits (d : ℕ) : List Bool := OwfCommit.V19NPRowCodec.natBits (Nat.clog 2 (d+1)) d

private theorem digitLength (d : ℕ) : (digits d).length = Nat.clog 2 (d+1) :=
  OwfCommit.V19NPRowCodec.natBits_length _ _

private theorem dimensionWidth (d : ℕ) :
    (digits d).length - 1 + (if ((digits d).drop 1).contains true then 1 else 0) = Nat.clog 2 d := by
  let w := Nat.clog 2 (d+1)
  have fit := Nat.le_pow_clog Nat.one_lt_two (d+1)
  change d+1 ≤ 2^w at fit
  cases eq : w with
  | zero =>
    rw [eq] at fit
    have zero : d = 0 := by simpa using fit
    subst d
    decide
  | succ k =>
    rw [eq] at fit
    have base : 2^k ≤ d := by
      by_contra! small
      have le : w ≤ k := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr small
      omega
    have large : d < 2^(k+1) := by omega
    have dl : (digits d).length = k+1 := (digitLength d).trans eq
    have lower : (digits d).drop 1 = OwfCommit.V19NPRowCodec.natBits k (d % 2^k) := by
      change (OwfCommit.V19NPRowCodec.natBits w d).drop 1 = _
      rw [eq,OwfCommit.V19NPRowCodec.natBits]
      rfl
    rw [dl,lower,digitNonzero _ _ (Nat.mod_lt _ (by positivity))]
    have reduced : d%2^k = d-2^k :=
      (Nat.mod_eq_sub_mod base).trans (Nat.mod_eq_of_lt (by rw [pow_succ] at large; omega))
    rw [reduced]
    by_cases exactPower : d = 2^k
    · rw [exactPower,Nat.clog_pow _ _ Nat.one_lt_two]
      simp
    · have upper : Nat.clog 2 d ≤ k+1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr large.le
      have gt : k < Nat.clog 2 d := by
        by_contra! ge
        have small := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp ge
        omega
      have nonzero : d-2^k ≠ 0 := by omega
      simp [nonzero]
      omega

private theorem encoded (d : ℕ) :
    V19NPRowCodec.encodeNat d = markers (digits d).length ++ false :: digits d := by
  rw [digitLength]
  simp [V19NPRowCodec.encodeNat,OwfCommit.V19NPRowCodec.unary,digits,markers,List.append_assoc]

private theorem skipField (f : Fin 2) (value : ℕ) (tail : List Bool) :
    Travels (cfg (frame (Fin.castLE (by decide) f) 0) (V19NPRowCodec.encodeNat value ++ tail) [] [] [])
      [] (4*(digits value).length+2) (cfg (frame f.succ 0) tail [] [] []) := by
  have count := readHeader (Fin.castLE (by decide) f) (digits value).length (digits value ++ tail) []
  rw [List.append_nil] at count
  have walk := count.then' (skipPayload f (digits value) tail)
  simpa only [encoded value,List.append_assoc,List.cons_append,List.nil_append,
    show 4*(digits value).length+2 = (2*(digits value).length+1)+(2*(digits value).length+1) by omega] using walk

private theorem readFields (J : Round) :
    ∃ t ≤ 4*(V19RoundInput.input J).length+4,
      Travels (program.start (V19RoundInput.input J)) [] t
        (outCfg 0 0 (V19NPRowCodec.encodeNat J.i.val ++ V19RoundInput.adjacency J.graph)
          (markers (Nat.clog 2 J.d)) []) := by
  let tail := V19NPRowCodec.encodeNat J.i.val ++ V19RoundInput.adjacency J.graph
  have starts (data) : program.start data = cfg 0 data [] [] [] := by
    congr 1
  have beforeN := skipField 0 J.n (V19NPRowCodec.encodeNat J.h ++ (V19NPRowCodec.encodeNat J.d ++ tail))
  have beforeH := skipField 1 J.h (V19NPRowCodec.encodeNat J.d ++ tail)
  have beforeD := readHeader 2 (digits J.d).length (digits J.d ++ tail) []
  rw [List.append_nil] at beforeD
  have header : V19NPRowCodec.encodeNat J.d ++ tail = markers (digits J.d).length ++ false :: (digits J.d ++ tail) := by
    rw [encoded,List.append_assoc,List.cons_append]
  rw [← header] at beforeD
  obtain ⟨t,upper,branch⟩ := readDimension (digits J.d) tail
  rw [dimensionWidth] at branch
  have walk := ((beforeN.then' beforeH).then' beforeD).then' branch
  refine ⟨t+(2*(digits J.d).length+1+(4*(digits J.h).length+2+(4*(digits J.n).length+2))),?_,?_⟩
  · simp only [V19RoundInput.input,V19NPRowCodec.encodeNat_length,List.length_append,digitLength] at upper ⊢
    omega
  · rw [starts]
    exact walk

open private OwfCommit.V19GateStream.Opcode.bits from V19GateStream
open private OwfCommit.V19VerifierScopeWitness.wire from V19VerifierScopeWitness

private def rawBlock (p : ℕ) : RawBlock :=
  ⟨p+1+2,[⟨.h (p+2),false⟩],[⟨.t (p+2),false⟩,⟨.t (p+2),false⟩],
    [⟨.x (p+2),false⟩,⟨.cnot (p+2) 0,false⟩,⟨.t 0,false⟩,⟨.t 0,false⟩,
      ⟨.cnot (p+2) 0,true⟩,⟨.x (p+2),true⟩]⟩

private theorem outputEncoding (p : ℕ) : wireOutput p 0 = encodeRaw (rawBlock p) := by
  have stages : List.finRange 8 = ([0,1,2,3,4,5,6,7] : List (Fin 8)) := by decide
  simp only [wireOutput,List.drop_zero,stages,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp [chunks,gateH,gateT,gateX,gateCX,wireEnd,rawBlock,encodeRaw,encodeWord,encodeStep,
    OwfCommit.V19GateStream.Opcode.bits,V19GateStream.unary,markers,List.replicate_add,List.append_assoc]

private theorem zeroRawOne (p : ℕ) :
    V19CanonicalPhaseWords.zeroRaw p 1 = (rawBlock p).zeroPhase := by
  unfold V19CanonicalPhaseWords.zeroRaw V19FiniteFlagPhase.zeroWorkspaceRaw
  rw [V19SZKPhaseToggle.borrowed]
  rfl

private theorem blockDecode (d : ℕ) :
    V19GateStream.decode (encodeRaw (rawBlock (Nat.clog 2 d))) =
      some (V19VerifierScopeWitness.physical d).block := by
  simp only [V19GateStream.decode,decodeRaw_encodeRaw,Option.bind_some]
  let p := Nat.clog 2 d
  have h := decodeStep_raw (.h (OwfCommit.V19VerifierScopeWitness.wire d)) false
  have f : (rawBlock p).forward.mapM (decodeStep (rawBlock p).qubits) =
      some (V19VerifierScopeWitness.physical d).forward := by
    change List.mapM (decodeStep (p+1+2)) [⟨(.h (OwfCommit.V19VerifierScopeWitness.wire d) : Local (p+1+2)).raw,false⟩] = _
    rw [List.mapM_cons,h]
    rfl
  have m : (rawBlock p).matchPhase.mapM (decodeStep (rawBlock p).qubits) =
      some (V19CanonicalPhaseWords.matchWord p 1 (by decide)) :=
    V19CanonicalPhaseWords.decode_matchRaw p 1 (by decide)
  have z : (rawBlock p).zeroPhase.mapM (decodeStep (rawBlock p).qubits) =
      some (V19CanonicalPhaseWords.zeroWord p 1) := by
    rw [← zeroRawOne]
    exact V19CanonicalPhaseWords.decode_zeroRaw p 1
  change validate (rawBlock p) = _
  unfold validate
  rw [f,m,z]
  rfl

private theorem machineRun (J : Round) :
    ∃ t, machine.run J.size (V19RoundInput.input J) =
      some ⟨encodeRaw (rawBlock (Nat.clog 2 J.d)),t⟩ := by
  obtain ⟨t,priorBound,walk⟩ := readFields J
  obtain ⟨time,outBound,out⟩ := outEval 0 (Nat.clog 2 J.d)
    (V19NPRowCodec.encodeNat J.i.val ++ V19RoundInput.adjacency J.graph)
  have result := walk.continueEval out
  simp only [List.nil_append,Fin.val_zero,outputEncoding] at result
  refine ⟨time+t,program.eval_more_fuel _ _ _ result ?_⟩
  have inputBound := V19RoundInput.input_length_le J
  have pBound : Nat.clog 2 J.d + 1 ≤ J.size := by
    simp [Round.size,SimulatorCost.size]
  change time+t ≤ 128*(J.size+1)^2
  change time ≤ 8*(3*Nat.clog 2 J.d+33) at outBound
  nlinarith

private theorem executeBlock (J : Round) :
    ∃ o, V19RoundGenerator.execute machine J = some o ∧
      o.block = (V19VerifierScopeWitness.physical J.d).block := by
  obtain ⟨t,ran⟩ := machineRun J
  let bits := encodeRaw (rawBlock (Nat.clog 2 J.d))
  have parsed : V19GateStream.decode bits = some (V19VerifierScopeWitness.physical J.d).block :=
    blockDecode J.d
  refine ⟨⟨⟨bits,t⟩,(V19VerifierScopeWitness.physical J.d).block,(decodeMetered bits).2⟩,?_,rfl⟩
  rw [V19RoundGenerator.execute,ran]
  change (do
    let block ← (decodeMetered bits).1
    some (⟨⟨bits,t⟩,block,(decodeMetered bits).2⟩ : Output)) = _
  rw [decodeMetered_fst,parsed]
  rfl

/-- The finite instruction table emits each complete physical round. -/
def compiler : V19RoundGenerator.Compiler where
  machine := machine
  completes J := by
    obtain ⟨o,ran,_⟩ := executeBlock J
    simp [ran]

theorem emitted (J : Round) : (compiler.result J).block = (V19VerifierScopeWitness.physical J.d).block := by
  obtain ⟨o,ran,block⟩ := executeBlock J
  rw [show o = compiler.result J from Option.some.inj (ran.symm.trans (compiler.ran J))] at block
  exact block

def generated (extra : ℕ → ℕ) :
    V19MeasuredSimulator.Generated (V19VerifierScope.native extra) where
  compiler _ := compiler
  program _ J := V19VerifierScopeWitness.physical J.d
  emitted _ := emitted
  valid _ J := V19VerifierScopeWitness.preserves J.d

noncomputable def registration :
    V19MeasuredSimulator.Registration (V19VerifierScope.native V19VerifierScope.inflated)
      V19VerifierScope.protocol :=
  (generated V19VerifierScope.inflated).exact (fun _ => V19VerifierScopeWitness.measured V19VerifierScope.inflated)

end OwfCommit.V19ScopeGenerator
