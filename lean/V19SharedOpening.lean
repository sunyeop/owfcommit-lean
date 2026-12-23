import V19GateOpening
import V19UniformWordMachine
import V19GateStream

/-! Interpret physical source, adaptive send, and opening words together with
their actual classical observations. The same measured data determines the
public report and the state retained for the following operation. -/
namespace OwfCommit.V19SharedOpening

open ClassicalInteraction ProverInstruments NativeSenderOpening RewindCircuit SimulatorCost Matrix
open V19UniformWordMachine V19GateOpening V19NPRowCodec
open scoped Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- True marks a literal message bit. False ends the message and leaves the
remaining bits as the current classical control. -/
def reportFields : Message → Option (Message × Message)
  | false::tail => some ([],tail)
  | true::b::tail => (reportFields tail).map fun (m,c) => (b::m,c)
  | _ => none

def reportFrame : Message → Message → Message
  | [], control => false::control
  | b::rest, control => true::b::reportFrame rest control

@[simp] theorem reportFields_frame (message control : Message) :
    reportFields (reportFrame message control) = some (message,control) := by
  induction message with
  | nil => rfl
  | cons b tail ih => simp [reportFrame,reportFields,ih]

theorem reportFields_length {bits message control : Message}
    (h : reportFields bits = some (message,control)) : message.length+control.length ≤ bits.length := by
  induction bits using List.twoStepInduction generalizing message control with
  | nil => simp [reportFields] at h
  | singleton tag =>
    cases tag with
    | false => simp [reportFields] at h; obtain ⟨rfl,rfl⟩ := h; simp
    | true => simp [reportFields] at h
  | cons_cons tag b rest ih _ =>
    cases tag with
    | false => simp [reportFields] at h; obtain ⟨rfl,rfl⟩ := h; simp
    | true =>
      cases e : reportFields rest with
      | none => simp [reportFields,e] at h
      | some p =>
        obtain ⟨m,c⟩ := p
        simp [reportFields,e] at h
        obtain ⟨rfl,rfl⟩ := h
        have size := ih e
        simp only [List.length_cons]
        omega

def decodeReport : Message → Option (Message × Message)
  | true::tail => reportFields tail
  | _ => none

@[simp] theorem decodeReport_frame (message control : Message) :
    decodeReport (true::reportFrame message control) = some (message,control) := reportFields_frame ..

theorem decodeReport_length {bits message control : Message}
    (h : decodeReport bits = some (message,control)) : message.length+control.length ≤ bits.length := by
  cases bits with
  | nil => simp [decodeReport] at h
  | cons tag tail =>
    cases tag with
    | false => simp [decodeReport] at h
    | true => exact (reportFields_length h).trans (Nat.le_succ _)

/-- Decode a finite classical observer on the actual emitted bits. Timeout
is the empty word, so a timed-out adaptive send is a public abort. -/
def observe (M : Machine) (n : ℕ) (query : Message) : {x : Message // x.length ≤ M.fuel n} :=
  match h : M.run n query with
  | none => ⟨[],by simp⟩
  | some out => ⟨out.output,(M.run_bounds h).1.trans (M.run_bounds h).2⟩

def report (M : Machine) (n : ℕ) (query : Message) {q : ℕ} (outcome : Fin (2^q)) :
    Option (Message × Message) :=
  decodeReport (observe M n (query ++ List.ofFn ((V19FiniteGateSet.basis q).symm outcome))).val

theorem report_length (M : Machine) (n : ℕ) (query : Message) {q : ℕ} (outcome : Fin (2^q))
    {m c : Message} (h : report M n query outcome = some (m,c)) :
    m.length ≤ M.fuel n ∧ c.length ≤ M.fuel n := by
  have size := (decodeReport_length h).trans
    (observe M n (query ++ List.ofFn ((V19FiniteGateSet.basis q).symm outcome))).property
  omega

theorem report_timeout (M : Machine) (n : ℕ) (query : Message) {q : ℕ} (outcome : Fin (2^q))
    (h : M.run n (query ++ List.ofFn ((V19FiniteGateSet.basis q).symm outcome)) = none) :
    report M n query outcome = none := by
  unfold report observe
  split <;> simp_all [decodeReport]

def controlCodec : ControlCodec Message := ⟨id,some,fun _ => rfl⟩

/-- A physical word and a blank basis placement. The environment's suffix
is measured in the computational basis or discarded according to use. -/
structure Word (d e : ℕ) where
  env : ℕ
  blank : Fin d ↪ Fin (e*2^env)
  gates : List (Step V19FiniteGateSet.gates (e*2^env))

private def resizeWord {a b : ℕ} (h : a=b) (l : List (Step V19FiniteGateSet.gates a)) :
    List (Step V19FiniteGateSet.gates b) := h ▸ l

@[simp] private theorem resizeWord_length {a b : ℕ} (h : a=b) (l : List (Step V19FiniteGateSet.gates a)) :
    (resizeWord h l).length = l.length := by subst b; rfl

/-- Generate a physical operation using the forward list parsed from one
actual classical program run. The fresh suffix is initialized at zero. -/
def Word.load (M : Machine) (p env n : ℕ) (query : Message) : Option (Word (2^p) (2^p)) := do
  let out ← M.run n query
  let block ← (V19GateStream.decodeMetered out.output).1
  if same : block.qubits = p+env then
    let blank : Fin (2^p) ↪ Fin (2^p*2^env) :=
      ⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
    some ⟨env,blank,resizeWord ((congrArg (2^·) same).trans (pow_add 2 p env)) block.forward⟩
  else none

theorem Word.load_length {M : Machine} {p env n : ℕ} {query : Message} {W : Word (2^p) (2^p)}
    (h : Word.load M p env n query = some W) : W.gates.length ≤ M.fuel n := by
  unfold Word.load at h
  cases ran : M.run n query with
  | none => simp [ran] at h
  | some out =>
    cases read : V19GateStream.decode out.output with
    | none => simp [ran,read] at h
    | some block =>
      by_cases width : block.qubits = p+env
      · simp [ran,read,width] at h
        subst W
        have count := V19GateStream.decode_size read
        have clock := M.run_bounds ran
        simp only [V19GateStream.Block.size] at count
        simp only [resizeWord_length]
        omega
      · simp [ran,read,width] at h

noncomputable section

open private OwfCommit.NativeResponseSectors.insert_gram from NativeResponseSectors
open private OwfCommit.ResponseMeasurement.proj_pos from ResponseMeasurement

namespace Word

variable {d e : ℕ} (W : Word d e)

def columns : Rect d (e*2^W.env) := V19MeasuredGateError.initialized (ProverResponseLaw.insert W.blank)
  (V19MeasuredGateError.wordUnitary W.gates)

theorem isometry : W.columnsᴴ * W.columns = 1 :=
  V19MeasuredGateError.initialized_gram _ (OwfCommit.NativeResponseSectors.insert_gram W.blank) _

def discard : OutputChannel.Channel d e := V19MeasuredGateError.channel e (2^W.env) W.columns W.isometry

def record (W : Word d d) {C : Type} (labels : Fin (2^W.env) → Option (Message × C)) : Action C d :=
  V19MeasuredGateError.action W.columns W.isometry labels

def send (W : Word d d) (M : Machine) (n : ℕ) (query : Message) : Action Message d :=
  W.record (report M n query)

theorem send_length (W : Word d d) (M : Machine) (n : ℕ) (query : Message)
    (i : Fin (W.send M n query).outcomes) {m c : Message}
    (h : (W.send M n query).report i = some (m,c)) : m.length ≤ M.fuel n ∧ c.length ≤ M.fuel n :=
  report_length M n query i h

/-- The physical send's conditional state and decoded public report come
from one measurement of the very same initialized word. -/
theorem send_law (W : Word d d) (M : Machine) (n : ℕ) (query : Message) (ρ : State d) :
    (W.send M n query).run ρ =
    (((W.send M n query).outcomeLaw ρ).map fun i =>
      (report M n query i).map fun (m,c) => (m,c,(W.send M n query).posterior ρ i)) := rfl

theorem send_branch (W : Word d d) (M : Machine) (n : ℕ) (query : Message) (ρ : State d)
    (i : Fin (2^W.env)) :
    (W.send M n query).branch ρ i =
      let K := V19MeasuredGateError.kraus d (2^W.env) W.columns i
      K * ρ.density * Kᴴ := by
  simp [send,record,V19MeasuredGateError.action,Action.branch]

end Word

section Source

open ArgumentReduction RelationExecution V19HeavyParentInstrument

def blankState {d : ℕ} (i : Fin d) : State d where
  density := EdgeDephasing.selectionProjector (fun a => decide (a=i))
  positive := OwfCommit.ResponseMeasurement.proj_pos _
  normalized := by simp [EdgeDephasing.selectionProjector,Matrix.trace,Matrix.diag]

def statementOutput (M : Machine) (n : ℕ) (query : Message) : V19NPGenerator.Output (M.fuel n) :=
  let out := observe M n query
  ⟨⟨out.val.length,Nat.lt_succ_of_le out.property⟩,out.val.get⟩

@[simp] theorem statementOutput_value (M : Machine) (n : ℕ) (query : Message) :
    V19NPGenerator.statement (statementOutput M n query) = (observe M n query).val :=
  List.ofFn_get _

/-- Retain the conditional prover memory and decode only the statement from
the environment label of the source's physical word. -/
def sourceWord {d : ℕ} (W : Word d d) (M : Machine) (n : ℕ) (query : Message) :
    Program (V19NPGenerator.Output (M.fuel n)) d where
  Path := Fin (2^W.env)
  pathFintype := inferInstance
  instrument := (W.record (C := Unit) (fun _ => none)).instrument
  report i := statementOutput M n (query ++ List.ofFn ((V19FiniteGateSet.basis W.env).symm i))

structure Source (R : Relation) (M : Machine) (n : ℕ) where
  memory : ℕ
  blank : Fin memory
  word : Word memory memory
  query : Message
  falseOnSupport : ∀ i ∈ (SourceStopExecution.Quantum.law (sourceWord word M n query).instrument
    (blankState blank)).support, ¬ HasWitness R (V19NPGenerator.statement ((sourceWord word M n query).report i))

def Source.generator {R : Relation} {M : Machine} {n : ℕ} (S : Source R M n) : V19NPGenerator.Generator R where
  width := M.fuel n
  memory := S.memory
  initial := blankState S.blank
  program := sourceWord S.word M n S.query
  falseOnSupport := S.falseOnSupport

theorem Source.generated_width {R : Relation} {M : Machine} {n : ℕ} (S : Source R M n) :
    S.generator.width = M.fuel n := rfl

/-- Forget only the proof of falsity. The state conditioned on the observed
statement is exactly the state of the initialized source circuit. -/
theorem Source.joint_observation {R : Relation} {M : Machine} {n : ℕ} (S : Source R M n) :
    (S.generator.law.map fun x => (x.statement,x.prover)) =
    ((sourceWord S.word M n S.query).run (blankState S.blank)).map (fun (out,ρ) =>
      (V19NPGenerator.statement out, ⟨S.memory,ρ.density,ρ.positive,ρ.normalized⟩)) :=
  S.generator.joint_law

open HamiltonianProtocol GraphInteraction

/-- Graph operations are physical addressed words selected from the public
query and the private classical control. Their observations all use one
fixed finite classical transducer. -/
structure GraphProgram (R : Relation) where
  observer : Machine
  source : ∀ n, Source R observer n
  startQuery : ℕ → Message → GraphInstance → Message
  send : (P : BitProtocol) → ℕ → Message → (G : GraphInstance) → (d : ℕ) →
    ℕ → Edge G.vertices → Commitments G.vertices → Transcript → Message → Word d d × Message
  answer : (P : BitProtocol) → ℕ → Message → (G : GraphInstance) → (d : ℕ) →
    ℕ → Commitments G.vertices → Bool → Message → Word d d × Message

def graphFamily (R : Relation) : Family R where
  Program := GraphProgram R
  Control _ _ := Message
  generate A n := (A.source n).generator.law
  start A n x G := (observe A.observer n (A.startQuery n x G)).val
  circuits A P n x G d := {
    send j e earlier t c := let op := A.send P n x G d j e earlier t c
      op.1.send A.observer n op.2
    answer j earlier b c := let op := A.answer P n x G d j earlier b c
      op.1.send A.observer n op.2 }

def graphGenerators {R : Relation} (A : (graphFamily R).Program) (n : ℕ) : V19NPGenerator.Generator R :=
  (A.source n).generator

theorem graphGenerator_polynomial {R : Relation} (A : (graphFamily R).Program) :
    ∃ C k : ℕ, ∀ n, (graphGenerators A n).width ≤ C*(n+1)^k :=
  ⟨A.observer.coefficient,A.observer.degree,fun _ => le_rfl⟩

theorem graphControlBounds {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
    (A : (graphFamily R).Program) (P : BitProtocol) (n w : ℕ) (clock : A.observer.fuel n ≤ w) :
    V19NPCodecBounds.ControlBounds (graphFamily R) D A P n graphGenerators controlCodec w where
  start x _ := (observe A.observer n (A.startQuery n x.statement (D.target n x.statement))).property.trans clock
  send x _ j e earlier t c i _m _next _ h :=
    let op := A.send P n x.statement (D.target n x.statement) x.prover.dim j e earlier t c
    ((op.1.send_length A.observer n op.2 i h).2).trans clock
  answer x _ j t b c i _m _next _ h :=
    let op := A.answer P n x.statement (D.target n x.statement) x.prover.dim j t b c
    ((op.1.send_length A.observer n op.2 i h).2).trans clock

theorem graphWireBounds {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
    (A : (graphFamily R).Program) (P : BitProtocol) (n w : ℕ) (clock : A.observer.fuel n ≤ w)
    (honest : ∀ r t m, V19NPCodecBounds.Fits w t → m.length ≤ w → (P.reply n r t m).length ≤ w) :
    V19NPCodecBounds.WireBounds (graphFamily R) D A P n graphGenerators w where
  send x _ j e earlier t c i _m _next h :=
    let op := A.send P n x.statement (D.target n x.statement) x.prover.dim j e earlier t c
    ((op.1.send_length A.observer n op.2 i h).1).trans clock
  reply := honest

end Source

section Opening

open V19NPApproximatePrefix V19PublicModelAsymptotic

private theorem sum_le {α : Type} (cost : α → ℝ) (word : List α) (ε : ℝ)
    (bounded : ∀ s ∈ word, cost s ≤ ε) : (word.map cost).sum ≤ (word.length : ℝ)*ε := by
  induction word with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have tail := ih (fun g member => bounded g (List.mem_cons_of_mem _ member))
    linarith [bounded s List.mem_cons_self]

def WordBudget {G H : GateSet} {d e : ℕ} (ε : ℝ) (count : ℕ) (W : Initialized G H d e) : Prop :=
  W.source.length ≤ count ∧ ∀ s ∈ W.source, W.emit.error s.1 ≤ ε

theorem WordBudget.error_le {G H : GateSet} {d e : ℕ} {ε : ℝ} {count : ℕ} {W : Initialized G H d e}
    (bound : WordBudget ε count W) (nonnegative : 0 ≤ ε) : W.error ≤ (count : ℝ)*ε := by
  have cast : (W.source.length : ℝ) ≤ (count : ℝ) := by exact_mod_cast bound.1
  exact (sum_le (fun s => W.emit.error s.1) W.source ε bound.2).trans
    (mul_le_mul_of_nonneg_right cast nonnegative)

/-- A shared measured program. The source and target words use the same
computable report decoder, and the physical readout and witness labels are
part of the registered operation data. -/
structure Opening (G H : GateSet) where
  memory : ℕ
  output : ℕ
  start : Message
  observer : Machine
  length : ℕ
  initial : Initialized G H 1 memory
  send : ℕ → Transcript → Message → Initialized G H memory memory
  sendQuery : ℕ → Transcript → Message → Message
  prepare : Transcript → Message → Initialized G H memory output
  readout : Transcript → Message → Initialized G H output output
  readQuery : Transcript → Message → Message
  labelQuery : Transcript → Message → Message

namespace Opening

variable {G H : GateSet} (P : Opening G H)

def measuredSend (j : ℕ) (t : Transcript) (c : Message) : Send G H Message P.memory where
  word := P.send j t c
  report i := decodeReport (observe P.observer P.length (P.sendQuery j t c ++ encodeNat i.val)).val

def measuredRead (t : Transcript) (c : Message) : Read G H P.output where
  word := P.readout t c
  flag i := (observe P.observer P.length (P.readQuery t c ++ encodeNat i.val)).val.headD false

def label (t : Transcript) (c : Message) (i : Fin P.output) : Bool × Message :=
  let out := (observe P.observer P.length (P.labelQuery t c ++ encodeNat i.val)).val
  (out.headD false,out.drop 1)

def actual : Circuit where
  memory := P.memory
  output := P.output
  Control := Message
  control := P.start
  initial := V19InverterGateError.evolve P.initial.prepare.actual inputBlank
  send j t c := (P.measuredSend j t c).actual
  prepare t c := (P.prepare t c).prepare.actual
  bit t c i := (P.label t c i).1
  witness t c i := (P.label t c i).2
  distinguish t c := (P.measuredRead t c).actual

/-- No semantic attachment is assumed for the actual program. Its circuit
is exactly the target hardware generated from this common record. -/
def register : Sender G H P.actual where
  initial := P.initial
  send := P.measuredSend
  prepare := P.prepare
  readout := P.measuredRead
  initial_eq := rfl
  send_eq _ _ _ := rfl
  prepare_eq _ _ := rfl
  readout_eq _ _ := rfl

theorem measuredSend_length (j : ℕ) (t : Transcript) (c : Message)
    (i : Fin (P.send j t c).workspace) {m control : Message}
    (h : (P.measuredSend j t c).report i = some (m,control)) :
    m.length ≤ P.observer.fuel P.length ∧ control.length ≤ P.observer.fuel P.length := by
  have size := (decodeReport_length h).trans
    (observe P.observer P.length (P.sendQuery j t c ++ encodeNat i.val)).property
  omega

/-- The clock and approximation accuracy of the same elementary gates
being measured. No opening score comparison is supplied. -/
structure Budget where
  ε : ℝ
  nonnegative : 0 ≤ ε
  initCount : ℕ
  sendCount : ℕ
  prepareCount : ℕ
  readCount : ℕ
  initial : WordBudget ε initCount P.initial
  send : ∀ j t c, WordBudget ε sendCount (P.send j t c)
  prepare : ∀ t c, WordBudget ε prepareCount (P.prepare t c)
  read : ∀ t c, WordBudget ε readCount (P.readout t c)

namespace Budget

variable {P} (B : Budget P)

def work (rounds : ℕ) : ℕ := B.initCount + rounds*B.sendCount + B.prepareCount + B.readCount

def sender : Sender.Budget P.register where
  send := (B.sendCount : ℝ)*B.ε
  readout := (B.readCount : ℝ)*B.ε
  send_le j t c := (B.send j t c).error_le B.nonnegative
  readout_le t c := (B.read t c).error_le B.nonnegative

def opening : ℝ := 2*((B.prepareCount : ℝ)*B.ε+(B.readCount : ℝ)*B.ε)

theorem opening_nonnegative : 0 ≤ B.opening := by
  unfold opening
  have := B.nonnegative
  positivity

theorem opening_le (t : Transcript) (c : Message) :
    2*(P.register.prepare t c).error + 2*B.sender.readout ≤ B.opening := by
  have h := (B.prepare t c).error_le B.nonnegative
  change _ ≤ _ at h
  unfold opening sender
  change 2*(P.prepare t c).error + 2*((B.readCount : ℝ)*B.ε) ≤ _
  linarith

theorem total_le (rounds : ℕ) : (rounds : ℝ)*(2*B.sender.send)+B.opening+2*P.register.initial.error ≤
    2*(B.work rounds : ℝ)*B.ε := by
  have h := B.initial.error_le B.nonnegative
  unfold work opening sender
  simp only [Nat.cast_add,Nat.cast_mul]
  change (rounds : ℝ)*(2*((B.sendCount : ℝ)*B.ε)) +
    2*((B.prepareCount : ℝ)*B.ε+(B.readCount : ℝ)*B.ε)+2*P.initial.error ≤ _
  nlinarith only [h]

private theorem pow_budget {n precision degree work : ℕ} {ε : ℝ}
    (positive : 1 ≤ n) (steps : work ≤ (n+1)^degree) (accurate : ε ≤ inversePower n (precision+degree+1)) :
    2*(work : ℝ)*ε ≤ inversePower n precision := by
  let x : ℝ := (n : ℝ)+1
  have xPositive : 0 < x := by dsimp [x]; positivity
  have xLarge : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ n+1 by omega)
  have w : (work : ℝ) ≤ x^degree := by dsimp [x]; exact_mod_cast steps
  have first := mul_le_mul_of_nonneg_left accurate (show 0 ≤ 2*(work : ℝ) by positivity)
  have second := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (by norm_num : (0 : ℝ) ≤ 2))
    (inverse_pos n (precision+degree+1)).le
  refine first.trans (second.trans ?_)
  simp only [inversePower,Nat.cast_add,Nat.cast_one]
  change 2*x^degree*(x⁻¹)^(precision+degree+1) ≤ (x⁻¹)^precision
  rw [show precision+degree+1 = precision+1+degree by omega,pow_add]
  have cancel : x^degree*(x⁻¹)^degree = 1 := by rw [← mul_pow,mul_inv_cancel₀ xPositive.ne',one_pow]
  calc
    _ = 2*(x^degree*(x⁻¹)^degree)*(x⁻¹)^(precision+1) := by ring
    _ = (x⁻¹)^precision*(2*x⁻¹) := by rw [cancel,mul_one,pow_succ]; ring
    _ ≤ _ := by
      have factor : 2*x⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ xPositive).mpr (by simpa using xLarge)
      simpa using mul_le_mul_of_nonneg_left factor (by positivity : 0 ≤ (x⁻¹)^precision)

theorem precision (n rounds k degree : ℕ) (positive : 1 ≤ n) (steps : B.work rounds ≤ (n+1)^degree)
    (accurate : B.ε ≤ inversePower n (k+degree+1)) :
    (rounds : ℝ)*(2*B.sender.send)+B.opening+2*P.register.initial.error ≤ inversePower n k :=
  (B.total_le rounds).trans (pow_budget positive steps accurate)

end Budget

end Opening

/-- Keep the original program identifiers and execute their actual measured
words. This accepts any finite hardware description family. -/
def interpreter {G H : GateSet} {Code : Type} (generate : BitProtocol → Code → ℕ → Opening G H) : Interpreter where
  Program := Code
  circuit P code n := (generate P code n).actual

def registered {G H : GateSet} {Code : Type} (generate : BitProtocol → Code → ℕ → Opening G H)
    (P : BitProtocol) (code : Code) (n : ℕ) : Sender G H ((interpreter generate).circuit P code n) :=
  (generate P code n).register

end Opening

section Registration

open ArgumentReduction Filter V19PublicModelAsymptotic

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ a k : ℕ, ∀ n, (gens A n).width ≤ a*(n+1)^k)
  (key : V19Grid.KeyWire F) (f : FunctionFamily d) {G H : GateSet} {Code : Type}
  (generate : BitProtocol → Code → ℕ → Opening G H)

local notation "P" => V19PublicTheorem.protocol key f

/-- The remaining semantic comparison is confined to implementing the
canonical reduction on the source side. Target agreement and the full error
budget are derived from the registered measured words. -/
structure Compilation where
  widths : ∀ A n, V19NPEncodedProgram.Widths (U.Control A n)
  workspace : ∀ A n, V19NPBinarySender.Workspace U gens A n
  program : U.Program → ℕ → Code
  degree : U.Program → ℕ → ℕ
  bounds : ∀ A, ∀ᶠ n in atTop, V19NPEncodedProgram.Bounds U D gens key f A n (widths A n)
  reached : ∀ A, ∀ᶠ n in atTop, V19NPBinarySender.ReachedFits U D gens lengths key f A n
    (widths A n) (workspace A n)
  operations : ∀ A precision, ∀ᶠ n in atTop,
    let measured := generate P (program A precision) n
    ∃ budget : Opening.Budget measured,
      Nonempty (V19NativeSenderEncoding.Encoding
        (V19NPBinarySender.circuit U D gens lengths key f A n (widths A n) (workspace A n))
        measured.register.ideal) ∧
      budget.work ((P).rounds n) ≤ (n+1)^(degree A precision) ∧
      budget.ε ≤ inversePower n (precision+degree A precision+1)

def Compilation.toGateOpening (L : Compilation D U gens lengths key f generate) :
    V19GateOpening.Compilation D U gens lengths (interpreter generate) key f G H where
  widths := L.widths
  workspace := L.workspace
  program := L.program
  bounds := L.bounds
  reached := L.reached
  operations A precision := by
    filter_upwards [L.operations A precision,eventually_ge_atTop (1 : ℕ)] with n physical hn
    obtain ⟨B,encoding,work,err⟩ := physical
    exact ⟨registered generate P (L.program A precision) n,B.sender,B.opening,
      encoding,B.opening_nonnegative,B.opening_le,B.precision n _ precision _ hn work err⟩

end Registration
end
end OwfCommit.V19SharedOpening
