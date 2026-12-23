import V19InputSizedVerifier
import V19AdaptiveCompilerScope

/-! An actual finite verifier table that aborts and flips its first private
qubit at every positive retained width. It reads the original framed query. -/
namespace OwfCommit.V19InputSizedGateExample

open ClassicalInteraction GuessCircuitCost V19FiniteGateSet V19AdaptiveVerifierQuery
open Matrix SimulatorCost
open V19UniformWordMachine

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev Label := Fin 25

/-- Skip the phase tag and the round framing width, skip `n` and `h`,
and emit the private width followed by one addressed X instruction. -/
def program : Program :=
  ⟨1,24,#v[
    .pop 0 24 24 1, .pop 0 24 24 2, .pop 0 24 3 2,
    .pop 0 24 5 4, .push 1 true 3, .pop 1 7 6 6, .pop 0 24 5 5,
    .pop 0 24 9 8, .push 1 true 7, .pop 1 11 10 10, .pop 0 24 9 9,
    .pop 0 24 24 12, .pop 0 24 14 13, .emit true 12,
    .emit false 15, .emit true 16, .emit false 17, .emit true 18,
    .emit false 19, .emit false 20, .emit false 21, .emit false 22,
    .emit false 23, .emit false 24, .halt]⟩

def gatesMachine : Machine := ⟨program,96,2⟩

def verifier : V19AdaptiveVerifierProgram.Program := ⟨gatesMachine,V19UniformSender.haltMachine⟩

private def cfg (i : Label) (input buffer : Message) : Config program := ⟨i,#v[input,buffer]⟩

private inductive Steps : Config program → Message → ℕ → Config program → Prop where
  | here (s) : Steps s [] 0 s
  | go (step : program.step a = .advance b o) (rest : Steps b w time c) :
      Steps a (o.elim w (fun bit => bit::w)) (time+1) c

private theorem Steps.silent {a b c w time} (step : program.step a = .advance b none)
    (rest : Steps b w time c) : Steps a w (time+1) c := .go step rest

private theorem Steps.writes {a b c w time bit} (step : program.step a = .advance b (some bit))
    (rest : Steps b w time c) : Steps a (bit::w) (time+1) c := .go step rest

private theorem Steps.append {a b c x y i j} (left : Steps a x i b) (right : Steps b y j c) :
    Steps a (x++y) (j+i) c := by
  induction left with
  | here => exact right
  | @go a b o w time c step rest ih =>
    cases o <;> exact .go step (ih right)

private theorem Steps.eval {a b x i} (steps : Steps a x i b) (halt : program.step b = .halt) :
    program.eval (1+i) a = some ⟨x,1+i⟩ := by
  induction steps with
  | here => rw [Program.eval,halt]
  | @go a b o w time c step rest ih =>
    rw [Nat.add_succ,Program.eval,step]
    change ((program.eval (1+time) b).map (Result.prepend o)) = _
    rw [ih halt]
    rfl

private abbrev markers (n : ℕ) := List.replicate n true

private theorem phase (input : Message) : Steps (cfg 0 (true::true::input) []) [] 2 (cfg 2 input []) :=
  .silent (b := cfg 1 (true::input) []) rfl (.silent rfl (.here _))

private theorem frame (n : ℕ) (input : Message) :
    Steps (cfg 2 (markers n ++ false::input) []) [] (n+1) (cfg 3 input []) := by
  induction n with
  | zero => exact .silent rfl (.here _)
  | succ n ih =>
    simp only [markers,List.replicate_succ,List.cons_append]
    exact .silent rfl ih

private abbrev headerStart (second : Bool) : Label := if second then 7 else 3
private abbrev payloadStart (second : Bool) : Label := if second then 9 else 5
private abbrev fieldDone (second : Bool) : Label := if second then 11 else 7

private theorem fieldHeader (second : Bool) (n : ℕ) (input buffer : Message) :
    Steps (cfg (headerStart second) (markers n ++ false::input) buffer) [] (2*n+1)
      (cfg (payloadStart second) input (markers n++buffer)) := by
  induction n generalizing buffer with
  | zero => cases second <;> exact .silent rfl (.here _)
  | succ n ih =>
    have ordered : true :: (markers n ++ buffer) = markers n ++ true :: buffer := by
      rw [← List.cons_append,← List.replicate_succ, List.replicate_add, List.append_assoc]
      rfl
    simp only [markers,List.replicate_succ,List.cons_append]
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,ordered]
    cases second
    · exact .silent (b := cfg 4 (markers n ++ false::input) buffer) rfl (.silent rfl (ih (true::buffer)))
    · exact .silent (b := cfg 8 (markers n ++ false::input) buffer) rfl (.silent rfl (ih (true::buffer)))

private theorem fieldPayload (second : Bool) (bits tail : Message) :
    Steps (cfg (payloadStart second) (bits ++ tail) (markers bits.length)) [] (2*bits.length+1)
      (cfg (fieldDone second) tail []) := by
  induction bits with
  | nil => cases second <;> exact .silent rfl (.here _)
  | cons b bs ih =>
    simp only [markers,List.length_cons,List.replicate_succ,List.cons_append]
    rw [show 2*(bs.length+1)+1 = 2*bs.length+1+1+1 by omega]
    cases second
    · cases b <;> exact .silent (b := cfg 6 (_::(bs++tail)) (markers bs.length)) rfl (.silent rfl ih)
    · cases b <;> exact .silent (b := cfg 10 (_::(bs++tail)) (markers bs.length)) rfl (.silent rfl ih)

open private OwfCommit.V19NPRowCodec.natBits OwfCommit.V19NPRowCodec.natBits_length
  OwfCommit.V19NPRowCodec.unary from V19NPRowCodec

private abbrev width (a : ℕ) := Nat.clog 2 (a+1)
private def digits (a : ℕ) : Message := OwfCommit.V19NPRowCodec.natBits (width a) a

@[simp] private theorem digits_length (a : ℕ) : (digits a).length = width a :=
  OwfCommit.V19NPRowCodec.natBits_length _ _

private theorem encoded (a : ℕ) : V19NPRowCodec.encodeNat a = markers (width a) ++ false::digits a := by
  simp [V19NPRowCodec.encodeNat,OwfCommit.V19NPRowCodec.unary,digits,List.append_assoc]

private theorem field (second : Bool) (a : ℕ) (tail : Message) :
    Steps (cfg (headerStart second) (V19NPRowCodec.encodeNat a ++ tail) []) [] (4*width a+2)
      (cfg (fieldDone second) tail []) := by
  have head := fieldHeader second (width a) (digits a ++ tail) []
  have payload := fieldPayload second (digits a) tail
  simp only [List.append_nil] at head
  simp only [digits_length] at payload
  simpa only [encoded,List.append_assoc,List.cons_append,List.nil_append,
    show 4*width a+2 = (2*width a+1)+(2*width a+1) by omega] using head.append payload

private theorem positive_dimension_width (w : ℕ) : width (2^w) = w+1 := by
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have pos : 0 < (2 : ℕ)^w := by positivity
    rw [pow_succ]
    omega
  · by_contra h
    have le : width (2^w) ≤ w := by omega
    have tooSmall := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le
    omega

private theorem copyWidth (w : ℕ) (tail : Message) :
    Steps (cfg 12 (markers w ++ false::tail) []) (markers w) (2*w+1) (cfg 14 tail []) := by
  induction w with
  | zero => exact .silent rfl (.here _)
  | succ w ih =>
    simp only [markers,List.replicate_succ,List.cons_append]
    rw [show 2*(w+1)+1 = 2*w+1+1+1 by omega]
    exact .silent (b := cfg 13 (markers w ++ false::tail) []) rfl (.writes rfl ih)

private theorem dimension (w : ℕ) (tail : Message) :
    Steps (cfg 11 (V19NPRowCodec.encodeNat (2^w) ++ tail) []) (markers w) (2*w+2)
      (cfg 14 (digits (2^w) ++ tail) []) := by
  simp only [encoded,positive_dimension_width,markers,List.replicate_succ,List.append_assoc,List.cons_append]
  exact .silent rfl (copyWidth w _)

private def suffix : Message := [false,true,false,true,false,false,false,false,false,false]

private theorem emit (tail : Message) : Steps (cfg 14 tail []) suffix 10 (cfg 24 tail []) :=
  .writes (b := cfg 15 tail []) rfl (.writes (b := cfg 16 tail []) rfl (.writes (b := cfg 17 tail []) rfl
    (.writes (b := cfg 18 tail []) rfl (.writes (b := cfg 19 tail []) rfl (.writes (b := cfg 20 tail []) rfl
      (.writes (b := cfg 21 tail []) rfl (.writes (b := cfg 22 tail []) rfl (.writes (b := cfg 23 tail []) rfl
        (.writes rfl (.here _))))))))))

noncomputable def block (w : ℕ) (positive : 0 < w) : V19GateStream.Block :=
  ⟨w,[stepOf (.x ⟨0,positive⟩)],[],[]⟩

private theorem encode_block (w : ℕ) (positive : 0 < w) :
    V19GateStream.encode (block w positive) = markers w ++ suffix := by
  simp only [V19GateStream.encode,V19GateStream.encodeRaw,V19GateStream.unary,block,
    V19GateStream.Block.raw,List.append_assoc]
  rfl

open private OwfCommit.V19AdaptiveVerifierQuery.Query.encodePhase
  OwfCommit.V19AdaptiveVerifierQuery.Query.encodeHistory OwfCommit.V19AdaptiveVerifierQuery.Query.encodeStopped
  from V19AdaptiveVerifierQuery

private theorem runBlock (J : Round) (hist : V19AdaptiveVerifierProgram.History J.h)
    (w : ℕ) (positive : 0 < w) (dim : J.d = 2^w) :
    ∃ r : Result, gatesMachine.run J.size (V19AdaptiveVerifierProgram.request J hist .abort).encode = some r ∧
      r.output = V19GateStream.encode (block w positive) := by
  let tail := V19NPRowCodec.encodeNat J.i.val ++ V19RoundInput.adjacency J.graph ++
    OwfCommit.V19AdaptiveVerifierQuery.Query.encodeHistory hist.commitments ++
    OwfCommit.V19AdaptiveVerifierQuery.Query.encodeStopped hist.stopped
  let bytes := (V19RoundInput.input J).length
  let framed := markers bytes ++ false :: (V19NPRowCodec.encodeNat J.n ++
    (V19NPRowCodec.encodeNat J.h ++ (V19NPRowCodec.encodeNat (2^w) ++ tail)))
  have input : (V19AdaptiveVerifierProgram.request J hist .abort).encode = true::true::framed := by
    simp only [V19AdaptiveVerifierProgram.request,Query.encode,OwfCommit.V19AdaptiveVerifierQuery.Query.encodePhase,
      GraphWire.frame,V19RoundInput.input,framed,bytes,tail,dim,List.append_assoc,List.cons_append,List.nil_append]
  have pre := (phase framed).append (frame bytes _)
  have first := field false J.n (V19NPRowCodec.encodeNat J.h ++ (V19NPRowCodec.encodeNat (2^w) ++ tail))
  have next := field true J.h (V19NPRowCodec.encodeNat (2^w) ++ tail)
  have remaining := (dimension w tail).append (emit (digits (2^w) ++ tail))
  have steps := (((pre.append first).append next).append remaining)
  let cost := 1+(10+(2*w+2)+(4*width J.h+2+(4*width J.n+2+(bytes+1+2))))
  have done : program.eval cost (cfg 0 (true::true::framed) []) = some ⟨markers w ++ suffix,cost⟩ :=
    steps.eval (by rfl)
  refine ⟨⟨markers w ++ suffix,cost⟩, ?_, ?_⟩
  · have inputBound := V19RoundInput.input_length_le J
    have widthBound : w ≤ J.size := by
      simp only [Round.size,SimulatorCost.size,dim,Nat.clog_pow _ _ Nat.one_lt_two]
      omega
    have pos : 1 ≤ J.size := by simp [Round.size,SimulatorCost.size]
    have stronger : 2*width J.n + 2*width J.h ≤ bytes := by
      simp only [bytes,V19RoundInput.input_length,width]
      omega
    have cap : bytes ≤ 16*J.size^2 := inputBound
    have short : 4*width J.n+4*width J.h ≤ 2*bytes := by omega
    unfold Machine.run Program.run
    rw [input]
    change program.eval _ (cfg 0 (true::true::framed) []) = _
    refine program.eval_more_fuel _ _ _ done ?_
    change 1+(10+(2*w+2)+(4*width J.h+2+(4*width J.n+2+(bytes+1+2)))) ≤ 96*(J.size+1)^2
    nlinarith only [cap,short,widthBound,pos]
  · exact (encode_block w positive).symm

open private OwfCommit.V19SharedOpeningProgram.fromBlock from V19SharedOpeningProgram

private noncomputable def singleRegister {d : ℕ} (L : List (Step gates (d*1))) : V19SharedOpening.Word d d :=
  ⟨0,⟨fun i => finProdFinEquiv (i,0),fun _ _ eq => congrArg Prod.fst (finProdFinEquiv.injective eq)⟩,L⟩

noncomputable def flipWord (w : ℕ) (positive : 0 < w) : V19SharedOpening.Word (2^w) (2^w) :=
  singleRegister ((Nat.mul_one (2^w)).symm ▸ [stepOf (.x ⟨0,positive⟩)])

private theorem fromBlock_eq (w : ℕ) (positive : 0 < w) :
    OwfCommit.V19SharedOpeningProgram.fromBlock w (block w positive) le_rfl = flipWord w positive := by
  let W (e : ℕ) (dim : 2^w = 2^w*2^e) : V19SharedOpening.Word (2^w) (2^w) :=
    ⟨e,⟨fun i => finProdFinEquiv (i,0),fun _ _ eq => congrArg Prod.fst (finProdFinEquiv.injective eq)⟩,
      dim ▸ [stepOf (.x ⟨0,positive⟩)]⟩
  have atZero (e : ℕ) (eq : e = 0) (dim : 2^w = 2^w*2^e) : W e dim = flipWord w positive := by
    subst e
    rfl
  exact atZero (w-w) (Nat.sub_self _) (by rw [Nat.sub_self,pow_zero,Nat.mul_one])

/-- The same registered verifier loads its one-gate operation at every
positive width, for every graph, round, and public history. -/
theorem load_flip {n h w : ℕ} (positive : 0 < w) (graph : HamiltonianProtocol.Graph h)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) (hist : V19AdaptiveVerifierProgram.History h) :
    let J : Round := ⟨n,h,graph,2^w,i⟩
    V19AdaptiveVerifierProgram.load (V19InputSizedVerifier.reclock verifier J.size)
      (V19AdaptiveVerifierProgram.request J hist .abort) = some (flipWord w positive) := by
  dsimp only
  let J : Round := ⟨n,h,graph,2^w,i⟩
  obtain ⟨out,ran,output⟩ := runBlock J hist w positive rfl
  let q := V19AdaptiveVerifierProgram.request J hist .abort
  change V19AdaptiveVerifierProgram.load (V19InputSizedVerifier.reclock verifier q.round.size) q = _
  rw [V19InputSizedVerifier.load_eq verifier q]
  change V19SharedOpeningProgram.adaptive verifier J.size (2^w)
    (V19AdaptiveVerifierProgram.request J hist .abort).encode = _
  unfold V19SharedOpeningProgram.adaptive
  change (do
    let r ← gatesMachine.run J.size (V19AdaptiveVerifierProgram.request J hist .abort).encode
    let b ← (V19GateStream.decodeMetered r.output).1
    if dim : 2^Nat.clog 2 (2^w) = 2^w then
      if fit : Nat.clog 2 (2^w) ≤ b.qubits then
        some (dim ▸ OwfCommit.V19SharedOpeningProgram.fromBlock (Nat.clog 2 (2^w)) b fit)
      else none
    else none) = _
  rw [ran]
  have parsed : (V19GateStream.decodeMetered out.output).1 = some (block w positive) := by
    rw [V19GateStream.decodeMetered_fst,output,V19GateStream.decode_encode]
  dsimp only [Bind.bind,Option.bind]
  rw [parsed]
  dsimp only
  let atWidth (p : ℕ) : Option (V19SharedOpening.Word (2^w) (2^w)) :=
    if dim : 2^p = 2^w then
      if fit : p ≤ (block w positive).qubits then
        some (dim ▸ OwfCommit.V19SharedOpeningProgram.fromBlock p (block w positive) fit)
      else none
    else none
  change atWidth (Nat.clog 2 (2^w)) = _
  rw [Nat.clog_pow _ _ Nat.one_lt_two]
  have fit : w ≤ (block w positive).qubits := le_rfl
  simp only [atWidth,dite_eq_left rfl,dite_eq_left fit,fromBlock_eq]

open private OwfCommit.InstrumentDilation.discard_slice from InstrumentDilation

private theorem singleRegister_kraus {d : ℕ} (L : List (Step gates (d*1))) (a b : Fin d) :
    (singleRegister L).discard.kraus (0 : Fin 1) a b = run L (finProdFinEquiv (a,0)) (finProdFinEquiv (b,0)) := by
  change V19MeasuredGateError.kraus d 1 (singleRegister L).columns 0 a b = _
  rw [V19MeasuredGateError.kraus,OwfCommit.InstrumentDilation.discard_slice]
  let coord : Fin d ↪ Fin (d*1) := (singleRegister L).blank
  change (run L * ProverResponseLaw.insert coord) (finProdFinEquiv (a,0)) b = _
  simp [Matrix.mul_apply,ProverResponseLaw.insert,coord,singleRegister]

private theorem run_cast_entry {d e : ℕ} (eq : d = e) (L : List (Step gates d)) (i j : Fin e) :
    run (eq ▸ L) i j = run L (Fin.cast eq.symm i) (Fin.cast eq.symm j) := by subst e; rfl

private theorem flip_kraus (w : ℕ) (positive : 0 < w) (a b : Fin (2^w)) :
    (flipWord w positive).discard.kraus (0 : Fin 1) a b = (Local.denote (.x ⟨0,positive⟩)).val a b := by
  have entry := singleRegister_kraus ((Nat.mul_one (2^w)).symm ▸ [stepOf (.x ⟨0,positive⟩)]) a b
  have coord (i : Fin (2^w)) : Fin.cast (Nat.mul_one (2^w)) (finProdFinEquiv (i,(0 : Fin 1))) = i := by
    apply Fin.ext
    change _ + 1 * i.val = i.val
    simp
  rw [run_cast_entry,coord,coord] at entry
  rw [SimulatorCost.run,SimulatorCost.run,Matrix.one_mul,step_forward] at entry
  exact entry

theorem abort_flip {n h w : ℕ} (positive : 0 < w) (graph : HamiltonianProtocol.Graph h)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) (hist : V19AdaptiveVerifierProgram.History h)
    {r : ℕ} (ρ : JointOperator (2^w) r) :
    let J : Round := ⟨n,h,graph,2^w,i⟩
    (V19AdaptiveVerifierProgram.terminal (V19InputSizedVerifier.reclock verifier J.size)
        (V19AdaptiveVerifierProgram.request J hist .abort)).branch () ρ =
      (V19AdaptiveCompilerScope.flip w positive).branch () ρ := by
  dsimp only
  rw [V19AdaptiveVerifierProgram.terminal_branch _ _ (load_flip positive graph i hist)]
  have comparison (j : Fin 1) : (flipWord w positive).discard.kraus j =
      (Local.denote (.x ⟨0,positive⟩)).val := by
    have zero : j = 0 := Subsingleton.elim ..
    subst j
    ext a b : 1
    exact flip_kraus w positive a b
  change (∑ j : Fin 1, (extendReference (2^w) r ((flipWord w positive).discard.kraus j)) * ρ *
    (extendReference (2^w) r ((flipWord w positive).discard.kraus j))ᴴ) = _
  simp only [comparison,V19AdaptiveCompilerScope.flip,Instrument.branch,Fintype.sum_unique]

/-- At each security length, every security-parameter-clocked verifier
agrees with the input state on a polynomially many-qubit probe where the
input-sized verifier flips it. -/
theorem separates (A : V19AdaptiveVerifierProgram.Program) {n h : ℕ}
    (graph : HamiltonianProtocol.Graph h) (i : Fin (SequentialSoundness.logSquaredRounds n))
    (hist : V19AdaptiveVerifierProgram.History h) :
    let w := V19AdaptiveCompilerScope.probeWidth A n
    let J := V19AdaptiveCompilerScope.probe A graph i
    let q := V19AdaptiveVerifierProgram.request J hist .abort
    let a := V19AdaptiveCompilerScope.blank w
    let ρ := V19AdaptiveCompilerScope.blankState w
    ((V19AdaptiveVerifierProgram.terminal A q).branch () ρ) a a = 1 ∧
      ((V19AdaptiveVerifierProgram.terminal (V19InputSizedVerifier.reclock verifier J.size) q).branch () ρ) a a = 0 := by
  dsimp only
  refine ⟨(V19AdaptiveCompilerScope.abort_cannot_flip A graph i hist).1,?_⟩
  let w := V19AdaptiveCompilerScope.probeWidth A n
  let a := V19AdaptiveCompilerScope.blank w
  have law := abort_flip (w := w) (Nat.zero_lt_succ (A.gates.fuel n)) graph i hist
    (V19AdaptiveCompilerScope.blankState w)
  exact (congrArg (fun M : JointOperator (2^w) 1 => M a a) law).trans
    (V19AdaptiveCompilerScope.flip_blank_entry _ _)

end OwfCommit.V19InputSizedGateExample
