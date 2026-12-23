import V19ScopeGenerator

/-! A finite transducer for a fixed dimension and fixed typed gate word.
It selects the literal word on that dimension and retains the general
one-Hadamard implementation on other dimensions. -/
namespace OwfCommit.V19OperationalVerifierGenerator

open GuessCircuitCost V19GateStream V19UniformWordMachine V19RoundGenerator
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private structure Words where
  key : List Bool
  code : List Bool

private abbrev Words.emitBase (D : Words) := 17+2*D.key.length
private abbrev Words.legacyBase (D : Words) := D.emitBase+D.code.length+1
private abbrev Words.last (D : Words) := D.legacyBase+275
private abbrev Words.labels (D : Words) := D.last+1
private abbrev Label (D : Words) := Fin D.labels
private abbrev Stack := Fin 4

private def choose (D : Words) (k : ℕ) (fit : k ≤ D.key.length) : Label D :=
  ⟨16+2*k,by unfold Words.labels Words.last Words.legacyBase Words.emitBase; omega⟩

private def remember (D : Words) (k : ℕ) (fit : k < D.key.length) : Label D :=
  ⟨16+2*k+1,by unfold Words.labels Words.last Words.legacyBase Words.emitBase; omega⟩

private def emitting (D : Words) (k : ℕ) (fit : k ≤ D.code.length) : Label D :=
  ⟨D.emitBase+k,by unfold Words.labels Words.last Words.legacyBase; omega⟩

private def legacy (D : Words) (k : Fin 276) : Label D :=
  ⟨D.legacyBase+k.val,by unfold Words.labels Words.last; omega⟩

private def pre (D : Words) (i : Fin 16) : Label D :=
  ⟨i.val,by unfold Words.labels Words.last Words.legacyBase Words.emitBase; omega⟩

private def preInstruction (D : Words) (i : ℕ) : Instruction Stack (Label D) :=
  let p := pre D
  match i with
  | 0 => .pop 0 (p 0) (p 2) (p 1)
  | 1 => .push 1 true (p 0)
  | 2 => .pop 1 (p 4) (p 3) (p 3)
  | 3 => .pop 0 (p 0) (p 2) (p 2)
  | 4 => .pop 0 (p 4) (p 6) (p 5)
  | 5 => .push 1 true (p 4)
  | 6 => .pop 1 (choose D 0 (Nat.zero_le _)) (p 7) (p 7)
  | 7 => .pop 0 (p 0) (p 6) (p 6)
  | 8 => .push 0 false (p 10)
  | 9 => .push 0 true (p 10)
  | 10 => .pop 1 (legacy D 8) (p 11) (p 12)
  | 11 => .push 0 false (p 10)
  | 12 => .push 0 true (p 10)
  | _ => .halt

open private OwfCommit.V19ScopeGenerator.instruction from V19ScopeGenerator

private def relocate (D : Words) : Instruction Stack (Fin 276) → Instruction Stack (Label D)
  | .halt => .halt
  | .jump next => .jump (legacy D next)
  | .push s b next => .push s b (legacy D next)
  | .pop s e z o => .pop s (legacy D e) (legacy D z) (legacy D o)
  | .emit b next => .emit b (legacy D next)

private def tableEntry (D : Words) (i : Label D) : Instruction Stack (Label D) :=
  if old : D.legacyBase ≤ i.val then
    relocate D (OwfCommit.V19ScopeGenerator.instruction ⟨i.val-D.legacyBase,by
      have fit := i.isLt
      unfold Words.labels Words.last at fit
      omega⟩)
  else if emit : D.emitBase ≤ i.val then
    if index : i.val-D.emitBase < D.code.length then
      .emit D.code[i.val-D.emitBase] (emitting D (i.val-D.emitBase+1) (by omega))
    else .halt
  else if cmp : 16 ≤ i.val then
    let k := (i.val-16)/2
    if live : k < D.key.length then
      let b := D.key[k]
      if (i.val-16)%2 = 0 then
        .pop 0 (pre D 10) (if b then pre D 8 else remember D k live)
          (if b then remember D k live else pre D 9)
      else .push 1 b (choose D (k+1) (by omega))
    else .jump (emitting D 0 (by omega))
  else preInstruction D i.val

private abbrev program (D : Words) : Program := ⟨3,D.last, Vector.ofFn (tableEntry D)⟩

private def cfg (D : Words) (i : Label D) (input buffer a b : List Bool) : Config (program D) :=
  ⟨i,#v[input,buffer,a,b]⟩

private def modelStep (D : Words) (g : Instruction Stack (Label D))
    (input buffer a b : List Bool) : Transition (program D) :=
  let cells := (#v[input,buffer,a,b] : Vector (List Bool) 4)
  let mk (next : Label D) (cells : Vector (List Bool) 4) : Config (program D) :=
    ⟨next,cells⟩
  match g with
  | .halt => .halt
  | .jump next => .advance (mk next cells) none
  | .push s bit next => .advance (mk next (cells.set s.val (bit::cells[s.val]))) none
  | .pop s e z o =>
    match cells[s.val] with
    | [] => .advance (mk e cells) none
    | bit::rest => .advance (mk (if bit then o else z) (cells.set s.val rest)) none
  | .emit bit next => .advance (mk next cells) (some bit)

private theorem step_table (D : Words) (i : Label D) (input buffer a b : List Bool) :
    (program D).step (cfg D i input buffer a b) = modelStep D (tableEntry D i) input buffer a b := by
  have lookup : (program D).table[(cfg D i input buffer a b).label.val] = tableEntry D i := by
    simp [program,cfg,Fin.eta]
  unfold Program.step
  rw [lookup]
  cases tableEntry D i <;> rfl

private inductive Silent (D : Words) : Config (program D) → ℕ → Config (program D) → Prop where
  | here (s) : Silent D s 0 s
  | go (step : (program D).step s = .advance next none) (rest : Silent D next n t) :
      Silent D s (n+1) t

private theorem Silent.then' {D s t u n m} (first : Silent D s n t) (second : Silent D t m u) :
    Silent D s (m+n) u := by
  induction first with
  | here => exact second
  | go h _ ih => exact .go h (ih second)

private theorem Silent.eval {D s t n} (h : Silent D s n t) (eval : (program D).eval fuel t = some out) :
    (program D).eval (fuel+n) s = some ⟨out.output,out.steps+n⟩ := by
  induction h with
  | here => cases out; exact eval
  | go h _ ih =>
    rw [Nat.add_succ,Program.eval,h]
    dsimp only
    rw [ih eval]
    rfl

private theorem table_pre (D : Words) (k : Fin 16) : tableEntry D (pre D k) = preInstruction D k.val := by
  have low : (pre D k).val < 16 := k.isLt
  have first : ¬D.legacyBase ≤ (pre D k).val := by unfold Words.legacyBase Words.emitBase; omega
  have second : ¬D.emitBase ≤ (pre D k).val := by unfold Words.emitBase; omega
  unfold tableEntry
  rw [dite_eq_right first,dite_eq_right second,dite_eq_right (Nat.not_le_of_lt low)]
  rfl

open private OwfCommit.V19NPRowCodec.natBits OwfCommit.V19NPRowCodec.natBits_length
  OwfCommit.V19NPRowCodec.unary from V19NPRowCodec
open private OwfCommit.V19ScopeGenerator.markers OwfCommit.V19ScopeGenerator.digits
  OwfCommit.V19ScopeGenerator.encoded OwfCommit.V19ScopeGenerator.digitLength from V19ScopeGenerator
local notation "markers" => OwfCommit.V19ScopeGenerator.markers
local notation "digits" => OwfCommit.V19ScopeGenerator.digits

private theorem header (D : Words) (base : Fin 2) (n : ℕ) (tail buffer : List Bool) :
    let label (i : Fin 4) := pre D ⟨4*base.val+i.val,by omega⟩
    Silent D (cfg D (label 0) (markers n ++ false::tail) buffer [] []) (2*n+1)
      (cfg D (label 2) tail (markers n++buffer) [] []) := by
  dsimp only
  induction n generalizing buffer with
  | zero =>
    refine .go ?_ (.here _)
    fin_cases base <;> rw [step_table,table_pre] <;> rfl
  | succ n ih =>
    have walk := ih (true::buffer)
    have eq : markers n ++ true::buffer = markers (n+1) ++ buffer := by
      simp [OwfCommit.V19ScopeGenerator.markers,List.replicate_add,List.append_assoc]
    rw [eq] at walk
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
    refine .go (next := cfg D (pre D ⟨4*base.val+1,by omega⟩)
      (markers n++false::tail) buffer [] []) ?_ (.go ?_ walk)
    all_goals fin_cases base <;> rw [step_table,table_pre] <;> rfl

private theorem payload (D : Words) (base : Fin 2) (bits tail : List Bool) :
    Silent D (cfg D (pre D ⟨4*base.val+2,by omega⟩) (bits++tail) (markers bits.length) [] [])
      (2*bits.length+1) (cfg D (if base=0 then pre D 4 else choose D 0 (Nat.zero_le _)) tail [] [] []) := by
  induction bits with
  | nil =>
    refine .go ?_ (.here _)
    fin_cases base <;> rw [step_table,table_pre] <;> rfl
  | cons bit bits ih =>
    rw [List.length_cons,show 2*(bits.length+1)+1 = (2*bits.length+1)+1+1 by omega]
    refine .go (next := cfg D (pre D ⟨4*base.val+3,by omega⟩)
      (bit::bits++tail) (markers bits.length) [] []) ?_ (.go ?_ ih)
    all_goals fin_cases base <;> cases bit <;> rw [step_table,table_pre] <;> rfl

private theorem field (D : Words) (base : Fin 2) (a : ℕ) (tail : List Bool) :
    Silent D (cfg D (pre D ⟨4*base.val,by omega⟩) (V19NPRowCodec.encodeNat a++tail) [] [] [])
      (4*(digits a).length+2) (cfg D (if base=0 then pre D 4 else choose D 0 (Nat.zero_le _)) tail [] [] []) := by
  have first := header D base (digits a).length (digits a++tail) []
  dsimp only at first
  rw [List.append_nil] at first
  have walk := first.then' (payload D base (digits a) tail)
  simpa only [OwfCommit.V19ScopeGenerator.encoded a,List.append_assoc,List.cons_append,Fin.val_zero,Nat.add_zero,
    show 4*(digits a).length+2 = (2*(digits a).length+1)+(2*(digits a).length+1) by omega] using walk

private theorem table_choose (D : Words) (k : ℕ) (live : k < D.key.length) :
    tableEntry D (choose D k live.le) =
      .pop 0 (pre D 10) (if D.key[k] then pre D 8 else remember D k live)
        (if D.key[k] then remember D k live else pre D 9) := by
  have first : ¬D.legacyBase ≤ 16+2*k := by unfold Words.legacyBase Words.emitBase; omega
  have second : ¬D.emitBase ≤ 16+2*k := by unfold Words.emitBase; omega
  simp only [tableEntry,choose,dite_eq_right first,dite_eq_right second,
    dite_eq_left (show 16 ≤ 16+2*k by omega), show (16+2*k-16)/2 = k by omega,
    show (16+2*k-16)%2 = 0 by omega, dite_eq_left live, ite_true]

private theorem table_remember (D : Words) (k : ℕ) (live : k < D.key.length) :
    tableEntry D (remember D k live) = .push 1 D.key[k] (choose D (k+1) (by omega)) := by
  have first : ¬D.legacyBase ≤ 16+2*k+1 := by unfold Words.legacyBase Words.emitBase; omega
  have second : ¬D.emitBase ≤ 16+2*k+1 := by unfold Words.emitBase; omega
  simp only [tableEntry,remember,dite_eq_right first,dite_eq_right second,
    dite_eq_left (show 16 ≤ 16+2*k+1 by omega),show (16+2*k+1-16)/2 = k by omega,
    show (16+2*k+1-16)%2 ≠ 0 by omega,dite_eq_left live,ite_false]

private theorem table_chosen (D : Words) :
    tableEntry D (choose D D.key.length le_rfl) = .jump (emitting D 0 (Nat.zero_le _)) := by
  have first : ¬D.legacyBase ≤ 16+2*D.key.length := by unfold Words.legacyBase Words.emitBase; omega
  have second : ¬D.emitBase ≤ 16+2*D.key.length := by unfold Words.emitBase; omega
  simp only [tableEntry,choose,dite_eq_right first,dite_eq_right second,
    dite_eq_left (show 16 ≤ 16+2*D.key.length by omega),
    show (16+2*D.key.length-16)/2 = D.key.length by omega,dite_eq_right (Nat.lt_irrefl _)]

private theorem restore (D : Words) (buffer input : List Bool) :
    Silent D (cfg D (pre D 10) input buffer [] []) (2*buffer.length+1)
      (cfg D (legacy D 8) (buffer.reverse++input) [] [] []) := by
  induction buffer generalizing input with
  | nil => exact .go (by rw [step_table,table_pre]; rfl) (.here _)
  | cons bit buffer ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show 2*(buffer.length+1)+1 = (2*buffer.length+1)+1+1 by omega]
    refine .go (next := cfg D (if bit then pre D 12 else pre D 11) input buffer [] []) ?_
      (.go ?_ (ih (bit::input)))
    all_goals cases bit <;> simp only [step_table,Bool.false_eq_true,ite_false,ite_true,table_pre] <;> rfl

private def removePrefix : List Bool → List Bool → Option (List Bool)
  | [], input => some input
  | _::_, [] => none
  | b::key, a::input => if a=b then removePrefix key input else none

private theorem remove_some (key input tail : List Bool) :
    removePrefix key input = some tail ↔ input = key++tail := by
  induction key generalizing input with
  | nil => simp [removePrefix]
  | cons b key ih =>
    cases input with
    | nil => simp [removePrefix]
    | cons a input => by_cases h : a=b <;> simp [removePrefix,h,ih]

private def destination (D : Words) (preBits key input : List Bool) : Config (program D) :=
  match removePrefix key input with
  | some tail => cfg D (emitting D 0 (Nat.zero_le _)) tail D.key.reverse [] []
  | none => cfg D (legacy D 8) (preBits++input) [] [] []

private theorem compare (D : Words) (preBits key input : List Bool) (parts : D.key = preBits++key) :
    ∃ n ≤ 4*key.length+2*preBits.length+3,
      Silent D (cfg D (choose D preBits.length (by simp [parts])) input preBits.reverse [] [])
        n (destination D preBits key input) := by
  induction key generalizing preBits input with
  | nil =>
    have all : preBits = D.key := by simpa using parts.symm
    subst preBits
    exact ⟨1,by simp,.go (by rw [step_table,table_chosen]; rfl) (.here _)⟩
  | cons b key ih =>
    have live : preBits.length < D.key.length := by simp [parts]
    have digit : D.key[preBits.length] = b := by simp [parts]
    cases input with
    | nil =>
      have done := restore D preBits.reverse []
      rw [List.reverse_reverse,List.length_reverse] at done
      refine ⟨2*preBits.length+1+1,by simp only [List.length_cons]; omega,.go ?_ done⟩
      rw [step_table,table_choose D _ live]
      rfl
    | cons a input =>
      by_cases same : a=b
      · subst a
        have splitKey : D.key = (preBits++[b])++key := by simpa [List.append_assoc] using parts
        obtain ⟨r,bound,later⟩ := ih (preBits++[b]) input splitKey
        have aligned : destination D (preBits++[b]) key input = destination D preBits (b::key) (b::input) := by
          unfold destination
          simp only [removePrefix,ite_true,List.append_assoc,List.singleton_append]
        rw [aligned] at later
        have mid : choose D (preBits++[b]).length (by simp [splitKey]) =
            choose D (preBits.length+1) (by omega) := Fin.ext (by simp [choose])
        simp only [mid,List.reverse_append,List.reverse_singleton,List.singleton_append] at later
        refine ⟨r+1+1,?_,.go (next := cfg D (remember D preBits.length live) input preBits.reverse [] []) ?_
          (.go ?_ later)⟩
        · simp only [List.length_append,List.length_cons,List.length_nil] at bound ⊢
          omega
        · rw [step_table,table_choose D _ live,digit]
          cases b <;> rfl
        · rw [step_table,table_remember,digit]
          rfl
      · have done := restore D preBits.reverse (a::input)
        rw [List.reverse_reverse,List.length_reverse] at done
        have miss : destination D preBits (b::key) (a::input) =
            cfg D (legacy D 8) (preBits++a::input) [] [] [] := by simp [destination,removePrefix,same]
        rw [miss]
        refine ⟨2*preBits.length+1+1+1,by simp only [List.length_cons]; omega,
          .go (next := cfg D (if a then pre D 9 else pre D 8) input preBits.reverse [] []) ?_
            (.go ?_ done)⟩
        · rw [step_table,table_choose D _ live,digit]
          cases a <;> cases b <;> simp_all [modelStep,cfg]
        · cases a <;> simp only [step_table,Bool.false_eq_true,ite_false,ite_true,table_pre] <;> rfl

private theorem table_emit (D : Words) (k : ℕ) (fit : k ≤ D.code.length) :
    tableEntry D (emitting D k fit) =
      if live : k < D.code.length then .emit D.code[k] (emitting D (k+1) (by omega)) else .halt := by
  have first : ¬D.legacyBase ≤ D.emitBase+k := by unfold Words.legacyBase; omega
  simp only [tableEntry,emitting,dite_eq_right first,dite_eq_left (Nat.le_add_right _ _),
    show D.emitBase+k-D.emitBase = k by omega]

private theorem emit (D : Words) (preBits rest input buffer : List Bool) (parts : D.code = preBits++rest) :
    (program D).eval (rest.length+1) (cfg D (emitting D preBits.length (by simp [parts])) input buffer [] []) =
      some ⟨rest,rest.length+1⟩ := by
  induction rest generalizing preBits with
  | nil =>
    have zero : preBits.length = D.code.length := by simp [parts]
    rw [Program.eval,step_table,table_emit,dite_eq_right (by omega : ¬preBits.length < D.code.length)]
    rfl
  | cons bit rest ih =>
    have live : preBits.length < D.code.length := by simp [parts]
    have digit : D.code[preBits.length] = bit := by simp [parts]
    have next : D.code = (preBits++[bit])++rest := by simpa [List.append_assoc] using parts
    have later := ih (preBits++[bit]) next
    have eqLabel : emitting D (preBits++[bit]).length (by simp [next]) =
        emitting D (preBits.length+1) (by omega) := Fin.ext (by simp [emitting])
    rw [eqLabel] at later
    change (program D).eval (rest.length+1+1)
      (cfg D (emitting D preBits.length live.le) input buffer [] []) = some ⟨bit::rest,rest.length+1+1⟩
    rw [Program.eval,step_table,table_emit,dite_eq_left live]
    simp only [modelStep,digit]
    change Option.map (Result.prepend (some bit))
      ((program D).eval (rest.length+1) (cfg D (emitting D (preBits.length+1) (by omega)) input buffer [] [])) = _
    rw [later]
    rfl

private theorem table_legacy (D : Words) (i : Fin 276) :
    tableEntry D (legacy D i) = relocate D (OwfCommit.V19ScopeGenerator.instruction i) := by
  unfold tableEntry
  have branch : D.legacyBase ≤ (legacy D i).val := Nat.le_add_right _ _
  rw [dite_eq_left branch]
  congr 2
  apply Fin.ext
  change D.legacyBase+i.val-D.legacyBase = i.val
  omega

private def liftCfg (D : Words) (s : Config V19ScopeGenerator.program) : Config (program D) :=
  ⟨legacy D s.label,s.cells⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] V19ScopeGenerator.program in
private theorem step_legacy (D : Words) (s : Config V19ScopeGenerator.program) :
    (program D).step (liftCfg D s) =
      match V19ScopeGenerator.program.step s with
      | .halt => .halt
      | .advance t b => .advance (liftCfg D t) b := by
  have old : V19ScopeGenerator.program.table[s.label.val] =
      OwfCommit.V19ScopeGenerator.instruction s.label := by
    simp [V19ScopeGenerator.program,Fin.eta]
  have new : (program D).table[(liftCfg D s).label.val] =
      relocate D (OwfCommit.V19ScopeGenerator.instruction s.label) := by
    simp only [program,liftCfg,Vector.getElem_ofFn,Fin.eta]
    exact table_legacy D s.label
  unfold Program.step
  rw [old,new]
  cases OwfCommit.V19ScopeGenerator.instruction s.label with
  | pop stack e z o =>
    simp only [relocate,liftCfg]
    split
    · rename_i eq
      rw [eq]
    · rename_i bit rest eq
      rw [eq]
      cases bit <;> rfl
  | halt | jump | push | emit => rfl

private theorem eval_legacy (D : Words) (s : Config V19ScopeGenerator.program) (fuel : ℕ) :
    (program D).eval fuel (liftCfg D s) = V19ScopeGenerator.program.eval fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    conv_lhs => rw [Program.eval,step_legacy]
    conv_rhs => rw [Program.eval]
    cases V19ScopeGenerator.program.step s <;> simp [ih]

open private OwfCommit.V19ScopeGenerator.cfg OwfCommit.V19ScopeGenerator.readHeader
  OwfCommit.V19ScopeGenerator.readDimension OwfCommit.V19ScopeGenerator.dimensionWidth
  OwfCommit.V19ScopeGenerator.outEval OwfCommit.V19ScopeGenerator.outputEncoding
  OwfCommit.V19ScopeGenerator.Travels.then' OwfCommit.V19ScopeGenerator.Travels.continueEval
  OwfCommit.V19ScopeGenerator.rawBlock OwfCommit.V19ScopeGenerator.blockDecode
  from V19ScopeGenerator

private theorem fallback (D : Words) (d : ℕ) (tail : List Bool) :
    ∃ t ≤ 29*(digits d).length+270, (program D).eval t
      (cfg D (legacy D 8) (V19NPRowCodec.encodeNat d++tail) [] [] []) =
      some ⟨encodeRaw (OwfCommit.V19ScopeGenerator.rawBlock (Nat.clog 2 d)),t⟩ := by
  have old := OwfCommit.V19ScopeGenerator.readHeader 2 (digits d).length (digits d++tail) []
  rw [List.append_nil] at old
  have initial : V19NPRowCodec.encodeNat d ++ tail = markers (digits d).length ++ false::(digits d++tail) := by
    rw [OwfCommit.V19ScopeGenerator.encoded,List.append_assoc,List.cons_append]
  rw [← initial] at old
  obtain ⟨scan,upper,scanRun⟩ := OwfCommit.V19ScopeGenerator.readDimension (digits d) tail
  rw [OwfCommit.V19ScopeGenerator.dimensionWidth] at scanRun
  have walked := OwfCommit.V19ScopeGenerator.Travels.then' old scanRun
  obtain ⟨output,limit,out⟩ := OwfCommit.V19ScopeGenerator.outEval 0 (Nat.clog 2 d) tail
  have result := OwfCommit.V19ScopeGenerator.Travels.continueEval walked out
  simp only [List.nil_append,Fin.val_zero,OwfCommit.V19ScopeGenerator.outputEncoding] at result
  refine ⟨output+(scan+(2*(digits d).length+1)),?_,?_⟩
  · change output ≤ 8*(3*Nat.clog 2 d+33) at limit
    have width : Nat.clog 2 d ≤ (digits d).length := by
      rw [OwfCommit.V19ScopeGenerator.digitLength]
      apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
      exact (Nat.le_succ d).trans (Nat.le_pow_clog Nat.one_lt_two _)
    omega
  · change (program D).eval _ (liftCfg D (OwfCommit.V19ScopeGenerator.cfg 8
      (V19NPRowCodec.encodeNat d ++ tail) [] [] [])) = _
    rw [eval_legacy]
    exact result

private def source (d : ℕ) (b : Block) : Words :=
  ⟨V19NPRowCodec.encodeNat d, V19GateStream.encode b⟩

def machine (d : ℕ) (b : Block) : Machine :=
  let D := source d b
  ⟨program D,256+4*D.key.length+D.code.length,2⟩

private def bitsFor (d : ℕ) (b : Block) (J : Round) : List Bool :=
  if J.d=d then V19GateStream.encode b
  else encodeRaw (OwfCommit.V19ScopeGenerator.rawBlock (Nat.clog 2 J.d))

open private OwfCommit.V19RoundInput.log_succ from V19RoundInput

private theorem run (d : ℕ) (b : Block) (J : Round) :
    ∃ t, (machine d b).run J.size (V19RoundInput.input J) = some ⟨bitsFor d b J,t⟩ := by
  let D := source d b
  let tail := V19NPRowCodec.encodeNat J.i.val ++ V19RoundInput.adjacency J.graph
  let dim := V19NPRowCodec.encodeNat J.d ++ tail
  have hN := field D 0 J.n (V19NPRowCodec.encodeNat J.h ++ dim)
  have hH := field D 1 J.h dim
  have header := hN.then' hH
  obtain ⟨middle,midBound,transition⟩ := compare D [] D.key dim rfl
  have path := header.then' transition
  have zeroLabel : pre D (⟨4*(0 : Fin 2).val,by decide⟩ : Fin 16) = pre D 0 :=
    congrArg (pre D) (Fin.ext rfl)
  rw [zeroLabel] at path
  have start : (program D).start (V19RoundInput.input J) = cfg D (pre D 0) (V19RoundInput.input J) [] [] [] := by
    congr 1
  have headBound : 4*(digits J.h).length+2+(4*(digits J.n).length+2) ≤
      4*(V19RoundInput.input J).length := by
    simp only [V19RoundInput.input,V19NPRowCodec.encodeNat_length,List.length_append,
      OwfCommit.V19ScopeGenerator.digitLength]
    omega
  have dBound : (digits J.d).length ≤ J.size+1 := by
    rw [OwfCommit.V19ScopeGenerator.digitLength]
    apply (OwfCommit.V19RoundInput.log_succ _).trans
    simp [Round.size,SimulatorCost.size]
    omega
  have inputBound := V19RoundInput.input_length_le J
  have enough (time : ℕ) (upper : time ≤ D.code.length+29*(digits J.d).length+270) :
      time+(middle+(4*(digits J.h).length+2+(4*(digits J.n).length+2))) ≤ (machine d b).fuel J.size := by
    change time+(middle+(4*(digits J.h).length+2+(4*(digits J.n).length+2))) ≤
      (256+4*D.key.length+D.code.length)*(J.size+1)^2
    have pos : 1 ≤ J.size := by simp [Round.size,SimulatorCost.size]
    have grow : 1 ≤ (J.size+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at midBound
    have scale := Nat.mul_le_mul_left (4*D.key.length+D.code.length) grow
    rw [Nat.mul_one] at scale
    rw [show 256+4*D.key.length+D.code.length = 256+(4*D.key.length+D.code.length) by omega,Nat.add_mul]
    nlinarith
  by_cases eq : J.d=d
  · have valid : removePrefix D.key dim = some tail := by
      apply (remove_some ..).mpr
      simp [dim,D,source,eq]
    have ending : destination D [] D.key dim =
        cfg D (emitting D 0 (Nat.zero_le _)) tail D.key.reverse [] [] := by simp [destination,valid]
    rw [ending] at path
    have whole := emit D [] D.code tail D.key.reverse rfl
    have result := path.eval whole
    let time := D.code.length+1+(middle+(4*(digits J.h).length+2+(4*(digits J.n).length+2)))
    have initial : (program D).eval time ((program D).start (V19RoundInput.input J)) =
        some ⟨bitsFor d b J,time⟩ := by
      rw [start]
      simpa only [bitsFor,eq,ite_true,V19RoundInput.input,dim,tail,source,D,time] using result
    exact ⟨time,(program D).eval_more_fuel _ _ _ initial (enough (D.code.length+1) (by omega))⟩
  · have invalid : removePrefix D.key dim = none := by
      cases same : removePrefix D.key dim with
      | none => rfl
      | some remaining =>
        have append := (remove_some ..).mp same
        have parsed := congrArg V19NPRowCodec.parseNat append
        change V19NPRowCodec.parseNat (V19NPRowCodec.encodeNat J.d++tail) =
          V19NPRowCodec.parseNat (V19NPRowCodec.encodeNat d++remaining) at parsed
        rw [V19NPRowCodec.parseNat_append,V19NPRowCodec.parseNat_append] at parsed
        exact (eq (congrArg Prod.fst (Option.some.inj parsed))).elim
    have ending : destination D [] D.key dim = cfg D (legacy D 8) dim [] [] [] := by
      simp [destination,invalid]
    rw [ending] at path
    obtain ⟨time,upper,tailRun⟩ := fallback D J.d tail
    have result := path.eval tailRun
    let cost := time+(middle+(4*(digits J.h).length+2+(4*(digits J.n).length+2)))
    have initial : (program D).eval cost ((program D).start (V19RoundInput.input J)) =
        some ⟨bitsFor d b J,cost⟩ := by
      rw [start]
      simpa only [bitsFor,eq,ite_false,V19RoundInput.input,dim,tail,cost] using result
    exact ⟨cost,(program D).eval_more_fuel _ _ _ initial (enough time (by omega))⟩

private def blockFor (d : ℕ) (b : Block) (J : Round) : Block :=
  if J.d=d then b else (V19VerifierScopeWitness.physical J.d).block

private theorem execution (d : ℕ) (b : Block) (J : Round) :
    ∃ o, execute (machine d b) J = some o ∧ o.block = blockFor d b J := by
  obtain ⟨t,ran⟩ := run d b J
  have parsed : V19GateStream.decode (bitsFor d b J) = some (blockFor d b J) := by
    by_cases eq : J.d=d
    · simp [bitsFor,blockFor,eq]
    · simpa only [bitsFor,blockFor,eq,ite_false] using OwfCommit.V19ScopeGenerator.blockDecode J.d
  refine ⟨⟨⟨bitsFor d b J,t⟩,blockFor d b J,(decodeMetered (bitsFor d b J)).2⟩,?_,rfl⟩
  rw [execute,ran]
  change (do
    let block ← (decodeMetered (bitsFor d b J)).1
    some (⟨⟨bitsFor d b J,t⟩,block,(decodeMetered (bitsFor d b J)).2⟩ : Output)) = _
  rw [decodeMetered_fst,parsed]
  rfl

/-- Generate the selected literal block or the dimension-generic fair-guess block. -/
def compiler (d : ℕ) (b : Block) : Compiler where
  machine := machine d b
  completes J := by
    obtain ⟨o,run,_⟩ := execution d b J
    simp [run]

theorem emitted (d : ℕ) (b : Block) (J : Round) :
    ((compiler d b).result J).block = if J.d=d then b else (V19VerifierScopeWitness.physical J.d).block := by
  obtain ⟨o,ran,selected⟩ := execution d b J
  have same : o = (compiler d b).result J := Option.some.inj (ran.symm.trans ((compiler d b).ran J))
  exact same ▸ selected

end OwfCommit.V19OperationalVerifierGenerator
