import OwfCommit.Model.SharedOpeningProgram
import OwfCommit.Trees.HonestTapeCost

/-!
# Adaptive senders and opening tests over the fixed gate alphabet

Two finite transducers operate at every security parameter. One writes gates for each
query and the other decodes measurement results and basis labels. An adaptive query
carries the public history and the sender's private classical control. The source
program fixes the number of qubits retained between calls.
-/
namespace OwfCommit.SenderMachine
open ClassicalInteraction NativeSenderOpening ProverInstruments SimulatorCost Matrix
open UniformWordMachine SharedOpening GateOpening NPRowCodec
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Initialize the memory, send at a specified round, prepare the opening, run the
distinguisher or read an opening label. -/
inductive Query where
  | source (n : ℕ)
  | send (n round : ℕ) (history : Transcript) (control : Message)
  | prepare (n : ℕ) (history : Transcript) (control : Message)
  | read (n : ℕ) (history : Transcript) (control : Message)
  | label (n : ℕ) (history : Transcript) (control : Message)

namespace Query

private def payload (n : ℕ) (t : Transcript) (c : Message) : Message :=
  GateStream.unary n ++ encodeTranscript t ++ GraphWire.frame c

/-- The tag identifies the operation. The round number is needed only for sending. -/
def encode : Query → Message
  | .source n => (SharedOpeningProgram.Query.source n).encode
  | .send n j t c => false::true::false::(encodeNat j ++ payload n t c)
  | .prepare n t c => false::true::true::payload n t c
  | .read n t c => true::false::payload n t c
  | .label n t c => true::true::payload n t c

private def parsePayload (input : Message) : Option ((ℕ × Transcript × Message) × Message) := do
  let (n,rest) ← GraphWire.readUnary input
  let (t,rest) ← parseTranscript rest
  let (c,tail) ← GraphWire.parseFrame rest
  pure ((n,t,c),tail)

def parse : Message → Option (Query × Message)
  | false::false::input => (GraphWire.readUnary input).map fun (n,tail) => (.source n,tail)
  | false::true::false::input => do
    let (j,rest) ← parseNat input
    let ((n,t,c),tail) ← parsePayload rest
    pure (.send n j t c,tail)
  | false::true::true::input => (parsePayload input).map fun ((n,t,c),tail) => (.prepare n t c,tail)
  | true::false::input => (parsePayload input).map fun ((n,t,c),tail) => (.read n t c,tail)
  | true::true::input => (parsePayload input).map fun ((n,t,c),tail) => (.label n t c,tail)
  | _ => none

@[simp] private theorem parsePayload_append (n : ℕ) (t : Transcript) (c tail : Message) :
    parsePayload (payload n t c ++ tail) = some ((n,t,c),tail) := by
  simp [parsePayload,payload,GateStream.unary,List.append_assoc,parseTranscript_append]

@[simp] theorem parse_encode (q : Query) (tail : Message) : parse (q.encode ++ tail) = some (q,tail) := by
  cases q <;> simp [parse,encode,SharedOpeningProgram.Query.encode,GateStream.unary,
    List.append_assoc,parseNat_append]

theorem encode_injective : Function.Injective encode := by
  intro a b eq
  have parsed := congrArg (fun x => parse (x ++ [])) eq
  exact congrArg Prod.fst (Option.some.inj (by simpa only [parse_encode] using parsed))

/-- Exact queries consume their entire payload. Measured queries append a
prefix-free address to the same payload. -/
def decode (input : Message) : Option Query := do
  let (q,tail) ← parse input
  if tail = [] then some q else none

@[simp] theorem decode_encode (q : Query) : decode q.encode = some q := by
  have parsed : parse q.encode = some (q,[]) := by simpa only [List.append_nil] using parse_encode q []
  simp [decode,parsed]

def parseObservation (input : Message) : Option (Query × ℕ) := do
  let (q,rest) ← parse input
  let (i,tail) ← parseNat rest
  if tail = [] then some (q,i) else none

@[simp] theorem parseObservation_encode (q : Query) (i : ℕ) :
    parseObservation (q.encode ++ encodeNat i) = some (q,i) := by
  have parsed : parseNat (encodeNat i) = some (i,[]) := by simpa using parseNat_append i []
  simp [parseObservation,parsed]

end Query

/-- A gate generator and an observer, each with its own polynomial instruction clock. -/
abbrev Program := SharedOpeningProgram.Hardware

def haltMachine : Machine := ⟨⟨0,0,#v[.halt]⟩,1,0⟩

def silent : Program := ⟨haltMachine,haltMachine⟩

instance : Inhabited Program := ⟨silent⟩

/-- Check a validity flag before running the observer on the serialized query and
measurement outcome. -/
def observer (A : Program) : Machine := SharedOpeningProgram.guarded A.observer

abbrev source (A : Program) (n : ℕ) := SharedOpeningProgram.sourcePhysical A n

/-- Number of private qubits retained after the source operation. -/
abbrev width (A : Program) (n : ℕ) : ℕ := (source A n).memoryBits

abbrev memory (A : Program) (n : ℕ) : ℕ := 2^(width A n)

open private OwfCommit.SharedOpeningProgram.noGate from OwfCommit.Model.SharedOpeningProgram

/-- Reuse the private register and allocate the environment described by the current gate
block. On an invalid description, run an empty word and set the observer guard to false. -/
def operation (A : Program) (n : ℕ) (query : Query) : Word (memory A n) (memory A n) × Message :=
  match SharedOpeningProgram.adaptive A n (memory A n) query.encode with
  | some word => (word,true::query.encode)
  | none => (OwfCommit.SharedOpeningProgram.noGate _,[false])

theorem source_size (A : Program) (n : ℕ) :
    width A n + (source A n).word.env + (source A n).word.gates.length ≤ A.gates.fuel n :=
  SharedOpeningProgram.sourcePhysical_size A n

theorem operation_size (A : Program) (n : ℕ) (query : Query) :
    let w := (operation A n query).1
    w.env + w.gates.length ≤ A.gates.fuel n := by
  unfold operation
  cases h : SharedOpeningProgram.adaptive A n (memory A n) query.encode with
  | none => exact Nat.zero_le _
  | some w => exact SharedOpeningProgram.adaptive_size A n _ _ h

/-- The private register and fresh environment together use at most twice the gate
generator's instruction bound. -/
theorem operation_width (A : Program) (n : ℕ) (query : Query) :
    width A n + (operation A n query).1.env ≤ 2 * A.gates.fuel n := by
  have init := source_size A n
  have localOp := operation_size A n query
  dsimp only at localOp
  omega

theorem width_polynomial (A : Program) : HonestArgumentCost.Polynomial (width A) :=
  ⟨A.gates.coefficient,A.gates.degree,fun n => (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (source_size A n))⟩

theorem observer_polynomial (A : Program) : HonestArgumentCost.Polynomial (observer A).fuel :=
  ⟨(observer A).coefficient,(observer A).degree,fun _ => le_rfl⟩

noncomputable section

local notation "G" => FiniteGateSet.gates

/-- Fixed-alphabet descriptions lower each instruction to itself, including
its inverse bit. Each elementary approximation error is exactly zero. -/
def fixedSubstitution (w : ℕ) : SZKApproximateWord.Substitution G G w where
  word op := [(op,false)]
  error _ := 0
  approximates op := by simp [SimulatorCost.run,step]

@[simp] theorem fixedSubstitution_decode {w : ℕ} (word : List (Step G w)) :
    (fixedSubstitution w).decode word = word := by
  induction word with
  | nil => rfl
  | cons s tail ih =>
    obtain ⟨op,b⟩ := s
    change (fixedSubstitution w).decodeStep (op,b) ++ (fixedSubstitution w).decode tail = (op,b)::tail
    rw [ih]
    cases b <;> rfl

def initialized {d e : ℕ} (w : Word d e) : Initialized G G d e :=
  ⟨2^w.env,w.blank,w.gates,fixedSubstitution _⟩

def initializeSource (s : SharedOpeningProgram.SourceWord) : Initialized G G 1 (2^s.memoryBits) :=
  ⟨2^s.word.env,⟨fun _ => s.word.blank 0,fun _ _ _ => Subsingleton.elim _ _⟩,
    s.word.gates,fixedSubstitution _⟩

@[simp] theorem initialized_target {d e : ℕ} (w : Word d e) : (initialized w).target = w.gates :=
  fixedSubstitution_decode w.gates

@[simp] theorem initializeSource_target (s : SharedOpeningProgram.SourceWord) :
    (initializeSource s).target = s.word.gates := fixedSubstitution_decode s.word.gates

/-- Interpret the two machines as preparation, adaptive sending, opening and readout
operations. The protocol enters the interaction through public replies and verification. -/
def describe (_P : BitProtocol) (A : Program) (n : ℕ) : Opening G G where
  memory := memory A n
  output := memory A n
  start := []
  observer := observer A
  length := n
  initial := initializeSource (source A n)
  send j t c := initialized (operation A n (.send n j t c)).1
  sendQuery j t c := (operation A n (.send n j t c)).2
  prepare t c := initialized (operation A n (.prepare n t c)).1
  readout t c := initialized (operation A n (.read n t c)).1
  readQuery t c := (operation A n (.read n t c)).2
  labelQuery t c := true::(Query.label n t c).encode

/-- Use this same program type and circuit interpretation for every bit protocol. -/
abbrev interpreter : Interpreter := SharedOpening.interpreter describe

def registered (P : BitProtocol) (A : Program) (n : ℕ) : Sender G G (interpreter.circuit P A n) :=
  SharedOpening.registered describe P A n

private theorem columns_eq {d e : ℕ} (L : Initialized G G d e) (exactWord : L.target = L.source) :
    L.sourceColumns = L.targetColumns := by
  rw [Initialized.sourceColumns, Initialized.targetColumns, exactWord]

private theorem isometries_eq {d e : ℕ} (L : Initialized G G d e) (exactWord : L.target = L.source) :
    (⟨L.sourceColumns,L.source_isometry⟩ : {M : RewindCircuit.Rect d (e * L.workspace) // Mᴴ*M = 1}) =
      ⟨L.targetColumns,L.target_isometry⟩ := Subtype.ext (columns_eq L exactWord)

private theorem prepare_eq {d e : ℕ} (L : Initialized G G d e) (exactWord : L.target = L.source) :
    L.prepare.ideal = L.prepare.actual := by
  let run := fun F : {M : RewindCircuit.Rect d (e * L.workspace) // Mᴴ*M = 1} =>
    MeasuredGateError.channel e L.workspace F.val F.property
  exact congrArg run (isometries_eq L exactWord)

private theorem send_eq {d : ℕ} (S : Send G G Message d) (exactWord : S.word.target = S.word.source) :
    S.ideal = S.actual := by
  let run := fun F : {M : RewindCircuit.Rect d (d * S.word.workspace) // Mᴴ*M = 1} =>
    MeasuredGateError.action F.val F.property S.report
  exact congrArg run (isometries_eq S.word exactWord)

private theorem read_eq {d : ℕ} (L : Read G G d) (exactWord : L.word.target = L.word.source) :
    L.ideal = L.actual := by
  let run := fun F : {M : RewindCircuit.Rect d (d * L.word.workspace) // Mᴴ*M = 1} =>
    MeasuredGateError.binaryReadout F.val F.property L.flag
  exact congrArg run (isometries_eq L.word exactWord)

/-- Identity substitution of the fixed gates preserves the complete sender circuit,
including its initial state, message reports and distinguishing operation. -/
theorem ideal_eq_actual (P : BitProtocol) (A : Program) (n : ℕ) :
    (describe P A n).register.ideal = (describe P A n).actual := by
  let B := (describe P A n).actual
  let L := (describe P A n).register
  have initial : L.initial.prepare.ideal = L.initial.prepare.actual :=
    prepare_eq _ (fixedSubstitution_decode _)
  have send j t c : (L.send j t c).ideal = (L.send j t c).actual := send_eq _ (fixedSubstitution_decode _)
  have prepare t c : (L.prepare t c).prepare.ideal = (L.prepare t c).prepare.actual :=
    prepare_eq _ (fixedSubstitution_decode _)
  have readout t c : (L.readout t c).ideal = (L.readout t c).actual := read_eq _ (fixedSubstitution_decode _)
  change L.ideal = B
  simp only [Sender.ideal, initial, send, prepare, readout, L.initial_eq, L.send_eq, L.prepare_eq, L.readout_eq]
  rfl

theorem send_invalid (P : BitProtocol) (A : Program) (n j : ℕ) (t : Transcript) (c : Message)
    (bad : SharedOpeningProgram.adaptive A n (memory A n) (Query.send n j t c).encode = none)
    (i : Fin ((describe P A n).send j t c).workspace) :
    ((describe P A n).measuredSend j t c).report i = none := by
  change decodeReport (observe (observer A) n ((operation A n (.send n j t c)).2 ++ encodeNat i.val)).val = none
  simp [operation,bad,observer,SharedOpeningProgram.guarded_false,decodeReport]

/-- A malformed send description leads to abort with probability one on every private input
state. -/
theorem send_invalid_run (P : BitProtocol) (A : Program) (n j : ℕ) (t : Transcript) (c : Message)
    (bad : SharedOpeningProgram.adaptive A n (memory A n) (Query.send n j t c).encode = none)
    (ρ : State (memory A n)) : ((interpreter.circuit P A n).send j t c).run ρ = PMF.pure none := by
  unfold Action.run
  have reports (i : Fin ((interpreter.circuit P A n).send j t c).outcomes) :
      ((interpreter.circuit P A n).send j t c).report i = none := send_invalid P A n j t c bad i
  simp only [reports,Option.map_none]
  exact PMF.map_const _ _

/-- The observer's clock bounds both the emitted message and the next private control word. -/
theorem send_lengths (P : BitProtocol) (A : Program) (n j : ℕ) (t : Transcript) (c : Message)
    (i : Fin ((interpreter.circuit P A n).send j t c).outcomes) {m next : Message}
    (h : ((interpreter.circuit P A n).send j t c).report i = some (m,next)) :
    m.length ≤ (observer A).fuel n ∧ next.length ≤ (observer A).fuel n :=
  (describe P A n).measuredSend_length j t c i h

/-- Every outcome of a malformed readout description has a false acceptance flag. -/
theorem read_invalid (P : BitProtocol) (A : Program) (n : ℕ) (t : Transcript) (c : Message)
    (bad : SharedOpeningProgram.adaptive A n (memory A n) (Query.read n t c).encode = none)
    (i : Fin ((describe P A n).readout t c).workspace) :
    ((describe P A n).measuredRead t c).flag i = false := by
  change (observe (observer A) n ((operation A n (.read n t c)).2 ++ encodeNat i.val)).val.headD false = false
  simp [operation,bad,observer,SharedOpeningProgram.guarded_false]

/-- A deterministic observer run gives the bit as the first output symbol and the witness as
the remaining word. A missing first bit defaults to false. -/
theorem label_eq (P : BitProtocol) (A : Program) (n : ℕ) (t : Transcript) (c : Message) (i : Fin (memory A n)) :
    ((interpreter.circuit P A n).bit t c i,(interpreter.circuit P A n).witness t c i) =
      let out := (observe (observer A) n (true::((Query.label n t c).encode ++ encodeNat i.val))).val
      (out.headD false,out.drop 1) := rfl

theorem witness_length (P : BitProtocol) (A : Program) (n : ℕ) (t : Transcript) (c : Message)
    (i : Fin (memory A n)) : ((interpreter.circuit P A n).witness t c i).length ≤ (observer A).fuel n := by
  have bounded := (observe (observer A) n (true::((Query.label n t c).encode ++ encodeNat i.val))).property
  change ((observe (observer A) n (true::((Query.label n t c).encode ++ encodeNat i.val))).val.drop 1).length ≤ _
  rw [List.length_drop]
  exact (Nat.sub_le ..).trans bounded

private theorem initialized_budget {d e : ℕ} (w : Word d e) (clock : ℕ) (size : w.gates.length ≤ clock) :
    WordBudget 0 clock (initialized w) := ⟨size,fun _ _ => le_rfl⟩

/-- All primitive gates are charged against the real word generator's
clock, including the initial preparation and both opening stages. -/
def budget (P : BitProtocol) (A : Program) (n : ℕ) : (describe P A n).Budget where
  ε := 0
  nonnegative := le_rfl
  initCount := A.gates.fuel n
  sendCount := A.gates.fuel n
  prepareCount := A.gates.fuel n
  readCount := A.gates.fuel n
  initial := ⟨(Nat.le_add_left ..).trans (source_size A n),fun _ _ => le_rfl⟩
  send j t c := initialized_budget _ _ ((Nat.le_add_left ..).trans (operation_size A n (.send n j t c)))
  prepare t c := initialized_budget _ _ ((Nat.le_add_left ..).trans (operation_size A n (.prepare n t c)))
  read t c := initialized_budget _ _ ((Nat.le_add_left ..).trans (operation_size A n (.read n t c)))

theorem budget_work (P : BitProtocol) (A : Program) (n : ℕ) :
    (budget P A n).work (P.rounds n) = (P.rounds n+3) * A.gates.fuel n := by
  simp only [Opening.Budget.work,budget]
  ring

open private OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.constant from OwfCommit.Trees.HonestTapeCost

/-- If the public round count is polynomial, the combined gate budget of the sender and
distinguisher is polynomial. -/
theorem budget_polynomial (P : BitProtocol) (A : Program) (rounds : HonestArgumentCost.Polynomial P.rounds) :
    HonestArgumentCost.Polynomial (fun n => (budget P A n).work (P.rounds n)) := by
  have fuel : HonestArgumentCost.Polynomial A.gates.fuel := ⟨A.gates.coefficient,A.gates.degree,fun _ => le_rfl⟩
  simp only [budget_work]
  exact OwfCommit.HonestTapeCost.Poly.mul
    (OwfCommit.HonestTapeCost.Poly.add rounds (OwfCommit.HonestTapeCost.Poly.constant 3)) fuel

/-- Along every reachable path the observer clock bounds the sender's messages and control.
A separate bound on receiver replies then controls the entire history. -/
theorem reached_widths (P : BitProtocol) (A : Program) (n w : ℕ) (live : Transcript → Bool)
    (clock : (observer A).fuel n ≤ w)
    (receiver : ∀ r t m, (P.reply n r t m).length ≤ w)
    {j : ℕ} {p : Position (interpreter.circuit P A n) P n}
    (reached : Reached (interpreter.circuit P A n) P n live j p) :
    p.control.length ≤ w ∧ ∀ e ∈ p.transcript, e.1.length ≤ w ∧ e.2.length ≤ w := by
  induction reached with
  | start => simp [NativeSenderOpening.start,interpreter,SharedOpening.interpreter,Opening.actual,describe]
  | @next j p q _ i _ arrival ih =>
    let C := interpreter.circuit P A n
    change reply C P n live p (NativeSenderOpening.report C P n p j i) = some q at arrival
    cases sendReport : (C.send j p.transcript p.control).report i with
    | none =>
      have reported : NativeSenderOpening.report C P n p j i = none := by
        change ((C.send j p.transcript p.control).report i).map _ = none
        rw [sendReport]
        rfl
      simp only [reported,reply,reduceCtorEq] at arrival
    | some words =>
      obtain ⟨m,c⟩ := words
      have bounds := send_lengths P A n j p.transcript p.control i sendReport
      let t := exchange C P n p m
      let ρ := (C.send j p.transcript p.control).posterior p.state i
      have reported : NativeSenderOpening.report C P n p j i = some (m,c,ρ) := by
        change ((C.send j p.transcript p.control).report i).map _ = some (m,c,ρ)
        rw [sendReport]
        rfl
      have arrival' : reply C P n live p (some (m,c,ρ)) = some q := by
        simpa only [reported] using arrival
      by_cases ok : live t = true
      · have pos : (⟨p.tape,t,c,ρ⟩ : Position C P n) = q := Option.some.inj (by
          simpa only [reply,show live (exchange C P n p m) = true from ok,ite_true] using arrival')
        subst q
        refine ⟨bounds.2.trans clock, ?_⟩
        intro e mem
        change e ∈ p.transcript ++ [(m,P.reply n p.tape p.transcript m)] at mem
        rcases List.mem_append.mp mem with earlier | last
        · exact ih.2 e earlier
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨bounds.1.trans clock,receiver _ _ _⟩
      · simp [reply,show live (exchange C P n p m) ≠ true from ok] at arrival'

end
end OwfCommit.SenderMachine
