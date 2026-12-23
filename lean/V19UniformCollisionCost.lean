import V19UniformCollisionPublic
import V19UniformHonestCalendar
import V19PublicModelSchedule

/-! Count calls on the actual finite branch path of the two-stage compiler.
The prices are costs of implementations of the named primitives. Finite
matrix descriptions do not supply those implementation costs by themselves. -/
namespace OwfCommit.V19UniformCollisionCost

open NativeSenderOpening ProverInstruments TwoPhaseCommitment V19PublicKey
open V19PrivateStopping V19KeyInjection V19HeavyParentInstrument V19UniformCollision
open V19UniformCollisionBackend V19BranchExecution
open scoped Classical
noncomputable section

open private OwfCommit.V19UniformCollision.routeWith OwfCommit.V19UniformCollision.stepCode
  OwfCommit.V19UniformCollision.routeStep OwfCommit.V19UniformCollision.maskCode
  OwfCommit.V19UniformCollision.arrivalRoute OwfCommit.V19UniformCollision.nativeStep
  OwfCommit.V19UniformCollision.replyTo from V19UniformCollision

/-- Price an original sender call, each recorder hook, a deterministic
controller step, each fair bit, and the terminal physical operations. -/
structure Prices where
  sender : ℕ
  capture : ℕ
  post : ℕ
  control : ℕ
  fairBit : ℕ
  prepareOpening : ℕ
  verifyOpening : ℕ
  initializeReflection : ℕ
  phases : ℕ
  sector : ℕ
  reflect : ℕ
  readCoordinate : ℕ

def Prices.nativeRound (p : Prices) : ℕ := p.sender + p.control
def Prices.emission (p : Prices) : ℕ := p.capture + (p.sender + p.control) + (p.post + p.control)
def Prices.recordedRound (p : Prices) : ℕ := p.emission + p.control
def Prices.tape (p : Prices) (w : ℕ) : ℕ := w * p.fairBit + p.control
def Prices.terminal (p : Prices) : ℕ :=
  p.control + (p.prepareOpening + p.verifyOpening + p.initializeReflection +
    p.phases + 2*p.sector + p.reflect + p.readCoordinate)

theorem Prices.native_le_recorded (p : Prices) : p.nativeRound ≤ p.recordedRound := by
  unfold Prices.nativeRound Prices.recordedRound Prices.emission
  omega

private theorem Prices.control_le_native (p : Prices) : p.control ≤ p.nativeRound := Nat.le_add_left _ _

private theorem Prices.control_le_recorded (p : Prices) : p.control ≤ p.recordedRound :=
  p.control_le_native.trans p.native_le_recorded

/-- Every physical branch keeps its own cost. The meter never participates
in choosing operations and does not change any Kraus operator. -/
structure Meter {X : Type} {d : ℕ} (P : Program X d) (budget : ℕ) where
  spent : P.Path → ℕ
  bounded : ∀ path, spent path ≤ budget

namespace Meter

variable {X Y : Type} {d c e : ℕ} {P : Program X d}

def report (M : Meter P c) : Program (X × ℕ) d where
  Path := P.Path
  pathFintype := P.pathFintype
  instrument := P.instrument
  report path := (P.report path,M.spent path)

theorem run_erase (M : Meter P c) (ρ : State d) :
    ((M.report.run ρ).map (fun out => (out.1.1,out.2))) = P.run ρ := by
  simp only [report,Program.run,PMF.map_comp]
  rfl

theorem support_bound (M : Meter P c) (ρ : State d) {out : (X × ℕ) × State d}
    (h : out ∈ (M.report.run ρ).support) : out.1.2 ≤ c := by
  obtain ⟨path,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact congrArg (fun p : (X × ℕ) × State d => p.1.2) eq ▸ M.bounded path.1

def constant (P : Program X d) (c : ℕ) : Meter P c := ⟨fun _ => c, fun _ => le_rfl⟩

def enlarge (M : Meter P c) (h : c ≤ e) : Meter P e := ⟨M.spent, fun path => (M.bounded path).trans h⟩

def thenDo (M : Meter P c) {K : X → Program Y d} (next : ∀ x, Meter (K x) e) :
    Meter (P.continueWith K) (c+e) where
  spent path := M.spent path.1 + (next (P.report path.1)).spent path.2
  bounded path := Nat.add_le_add (M.bounded path.1) ((next (P.report path.1)).bounded path.2)

theorem thenDo_spent (M : Meter P c) {K : X → Program Y d} (next : ∀ x, Meter (K x) e)
    (path : (P.continueWith K).Path) :
    (M.thenDo next).spent path = M.spent path.1 + (next (P.report path.1)).spent path.2 := rfl

def route {C : Circuit} {P : Program X C.memory} (M : Meter P c) (r : X → Y) (e : ℕ) :
    Meter (OwfCommit.V19UniformCollision.routeWith P r) (c+e) :=
  M.thenDo fun x => constant (Program.pure (r x) C.memory) e

end Meter

section Traversal

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (choose : Predicate D A n) (active : Active A n) (p : Prices)

def emitBefore (j : ℕ) (row : RowLabel D) : Meter (emitBeforeCode D j row) (p.capture + p.nativeRound) := by
  unfold emitBeforeCode
  apply (Meter.constant _ p.capture).thenDo
  rintro (_ | ⟨message,mem⟩)
  · exact (Meter.constant _ p.control).enlarge p.control_le_native
  · exact (Meter.constant _ p.sender).route _ p.control

def emit (j : ℕ) (row : RowLabel D) : Meter (emitCode D j row) p.emission := by
  unfold emitCode Prices.emission
  cases D.postSend with
  | none => exact (emitBefore D p j row).enlarge (Nat.le_add_right _ _)
  | some post =>
    apply (emitBefore D p j row).thenDo
    rintro (_ | packet)
    · exact (Meter.constant _ p.control).enlarge (Nat.le_add_left _ _)
    · exact (Meter.constant _ p.post).route _ p.control

def step (tape : Tape A n) (j : ℕ) (row : Option (RowLabel D)) :
    Meter (OwfCommit.V19UniformCollision.stepCode D A n R choose active tape j row) p.recordedRound := by
  cases row with
  | none => exact (Meter.constant _ p.control).enlarge p.control_le_recorded
  | some row => exact (emit D p j row).route _ p.control

def prefixMeter (tape : Tape A n) (j : ℕ) : Meter (prefixCode D A n R choose active tape j) (j*p.recordedRound) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact Meter.constant _ 0
  | succ j prior =>
    rw [prefixCode,Nat.succ_mul]
    exact prior.thenDo (step D A n R choose active p tape j)

def mask (j : ℕ) (row : Option (RowLabel D)) : Meter (OwfCommit.V19UniformCollision.maskCode D j row) p.recordedRound := by
  cases row with
  | none => exact (Meter.constant _ p.control).enlarge p.control_le_recorded
  | some row => exact (emit D p j row).route _ p.control

private abbrev cut (i : Fin (A.copies.count n)) := V19PreKeyExecution.boundary A n i
private abbrev rounds := (R.protocol A.copies.protocol).rounds n
private abbrev offset (i : Fin (A.copies.count n)) := answerAt A n i+1

def prepare (i : Fin (A.copies.count n)) (coins : Rest A n i) :
    Meter (V19UniformCollision.prepare D A n R choose active i coins) ((cut A n i+1)*p.recordedRound) := by
  unfold V19UniformCollision.prepare
  rw [Nat.succ_mul]
  exact (prefixMeter D A n R choose active p _ _).thenDo (mask D p _)

def arrive (tape : Tape A n) (i : Fin (A.copies.count n)) (row : Option (RowLabel D)) :
    Meter (arriveCode D A n R choose active tape i row) p.recordedRound := by
  cases row with
  | none => exact (Meter.constant _ p.control).enlarge p.control_le_recorded
  | some row => exact (emit D p (answerAt A n i) row).route _ p.control

def native (tape : Tape A n) (j : ℕ) (row : Option (RowLabel D)) :
    Meter (OwfCommit.V19UniformCollision.nativeStep D A n R tape j row) p.nativeRound := by
  cases row with
  | none => exact (Meter.constant _ p.control).enlarge p.control_le_native
  | some row => exact (Meter.constant _ p.sender).route _ p.control

def suffix (tape : Tape A n) (clock : ℕ) (row : Option (RowLabel D)) (later : ℕ) :
    Meter (suffixCode D A n R tape clock row later) (later*p.nativeRound) := by
  induction later with
  | zero => rw [Nat.zero_mul]; exact Meter.constant _ 0
  | succ j prior =>
    rw [suffixCode,Nat.succ_mul]
    exact prior.thenDo (native D A n R p tape (clock+j))

/-- The saved mask gets a classical answer, and hence no sender charge.
The only remaining recorder hooks occur in the selected digest round. -/
def postKey (i : Fin (A.copies.count n)) (key : Bits (A.setup n).keyWidth) (coins : Rest A n i)
    (saved : Option (SavedLabel D)) :
    Meter (V19UniformCollision.postKey D A n R choose active i key coins saved)
      (p.control+p.recordedRound+(rounds A n R-offset A n i)*p.nativeRound) := by
  unfold V19UniformCollision.postKey
  let tape := inject A n i key coins
  exact ((Meter.constant (resume D A n R i key coins saved) p.control).thenDo
    (arrive D A n R choose active p tape i)).thenDo
    (fun row => suffix D A n R p tape (offset A n i) row (rounds A n R-offset A n i))

end Traversal

section Terminal

open ClassicalInteraction Matrix V19OpeningReadout V19PhysicalReadout V19UniformCollisionReadout
open private OwfCommit.V19UniformCollisionReadout.verify OwfCommit.V19UniformCollisionReadout.all
  OwfCommit.V19UniformCollisionReadout.sector OwfCommit.V19UniformCollisionReadout.initializedGate
  OwfCommit.V19UniformCollisionReadout.selected OwfCommit.V19UniformCollisionReadout.coordinate
  OwfCommit.V19UniformCollisionReadout.rotated OwfCommit.V19UniformCollisionReadout.keep from V19UniformCollisionReadout

/-- Actual rectangular gate path, with an initial rectangular preparation
and then square operators in execution order. -/
structure TerminalTrace (d e : ℕ) where
  enter : Matrix (Fin e) (Fin d) ℂ
  enterCost : ℕ
  ops : List (ℕ × Operator e)

def TerminalTrace.operator {d e : ℕ} (t : TerminalTrace d e) : Matrix (Fin e) (Fin d) ℂ :=
  t.ops.foldl (fun input op => op.2 * input) t.enter

def TerminalTrace.cost {d e : ℕ} (t : TerminalTrace d e) : ℕ := t.enterCost + (t.ops.map Prod.fst).sum

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
  {test : OpeningTest} (D : V19OpeningReadout.Row A R n i test) (G : Dilation test.dim) (p : Prices)

/-- Realize every Kraus path by the original projectors and phase block.
The branch that already differs from the target skips reflection. -/
def terminalTrace (target : Bool) : V19UniformCollisionReadout.Path (test.dim*G.workspace) →
    TerminalTrace test.dim (test.dim*G.workspace)
  | none => ⟨G.init * (1-OwfCommit.V19UniformCollisionReadout.verify D), p.verifyOpening+p.initializeReflection,[]⟩
  | some none => ⟨OwfCommit.V19UniformCollisionReadout.initializedGate D G,
      p.verifyOpening+p.initializeReflection+p.phases,[(p.sector,1-OwfCommit.V19UniformCollisionReadout.all D G)]⟩
  | some (some (b,out)) =>
    let share := [(p.sector,OwfCommit.V19UniformCollisionReadout.sector D G b)]
    let reflection := if b = target then [(p.reflect,reflect G)] else []
    let checkCost := if b = target then p.sector else 0
    let check := OwfCommit.V19UniformCollisionReadout.keep D G target b
    ⟨OwfCommit.V19UniformCollisionReadout.initializedGate D G,p.verifyOpening+p.initializeReflection+p.phases,
      share ++ reflection ++ match out with
      | none => [(checkCost,1-check)]
      | some j => [(checkCost,check),(p.readCoordinate,OwfCommit.V19UniformCollisionReadout.coordinate G j)]⟩

theorem terminalTrace_operator (target : Bool) (path : V19UniformCollisionReadout.Path (test.dim*G.workspace)) :
    (terminalTrace D G p target path).operator = physicalKraus D G target path := by
  rcases path with _ | (_ | ⟨b,_ | j⟩)
  · rfl
  · rfl
  · by_cases hit : b = target <;> simp [TerminalTrace.operator,terminalTrace,physicalKraus,
      OwfCommit.V19UniformCollisionReadout.rotated,hit]
  · by_cases hit : b = target <;> simp [TerminalTrace.operator,terminalTrace,physicalKraus,
      OwfCommit.V19UniformCollisionReadout.rotated,hit]

theorem terminalTrace_bound (target : Bool) (path : V19UniformCollisionReadout.Path (test.dim*G.workspace)) :
    p.control + p.prepareOpening + (terminalTrace D G p target path).cost ≤ p.terminal := by
  rcases path with _ | (_ | ⟨b,_ | j⟩)
  · simp only [terminalTrace,TerminalTrace.cost,List.map_nil,List.sum_nil,add_zero,Prices.terminal]; omega
  · simp only [terminalTrace,TerminalTrace.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Prices.terminal]; omega
  · by_cases hit : b = target <;> simp [terminalTrace,TerminalTrace.cost,Prices.terminal,hit] <;> omega
  · by_cases hit : b = target <;> simp [terminalTrace,TerminalTrace.cost,Prices.terminal,hit] <;> omega

end Terminal

section Copy

variable {C : Circuit} (D : Recording C) {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (I : Index F) (f : FunctionFamily d) (R : PublicStop.Rule) (n : ℕ) (p : Prices)

private abbrev S := V19Grid.schedule I.wire f
variable (i : Fin ((S I f).copies.count n)) (w : ℕ)
  (choose : Predicate D (S I f) n) (active : Active (S I f) n)
  (slots : D.Memory → Fin ((S I f).copies.count n) → V19RecordedRun.Slots F n (2^w))

def localTape (A : Schedule) (n dim : ℕ) (i : Fin (A.copies.count n)) (p : Prices) :
    Meter (localCoins A n dim i) (p.tape (A.copies.receiverCoins n)) :=
  (Meter.constant (fairBits dim _) (_*p.fairBit)).thenDo fun _ => Meter.constant (Program.pure _ dim) p.control

def selectSlot (dim w : ℕ) (p : Prices) : Meter (slotCoins dim w) (p.tape w) :=
  (Meter.constant (fairBits dim w) (w*p.fairBit)).thenDo fun _ => Meter.constant (Program.pure _ dim) p.control

def firstCost (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n)) (w : ℕ) (p : Prices) : ℕ :=
  p.tape (A.copies.receiverCoins n) + ((cut A n i+1)*p.recordedRound + (p.tape w+p.control))

def secondCost (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (i : Fin (A.copies.count n)) (p : Prices) : ℕ :=
  p.control+p.recordedRound+(rounds A n R-offset A n i)*p.nativeRound+p.terminal

def copyFirstMeter (dummy : Bits (F.width n)) :
    Meter (copyFirst D n R I f i w choose active slots dummy) (firstCost (S I f) n i w p) := by
  unfold copyFirst firstCost
  refine (localTape (S I f) n C.memory i p).thenDo (fun coins => ?_)
  refine (prepare D (S I f) n R choose active p i coins).thenDo (fun saved => ?_)
  exact (selectSlot C.memory w p).thenDo fun l => Meter.constant (Program.pure
    ((saved.bind (fun m => slots m.packet.memory i l)).getD dummy,coins,saved,l) _) p.control

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
  (blank : Fin C.memory)

/-- Charge the complete preparation, projector/reflection path, and
classical terminal routing. Failure in the classical screen needs no gates. -/
def readout (tape : Tape (S I f) n) (target : Bits (F.width n)) (entry : Option (Bits (F.width n)))
    (t : Transcript) (c : C.Control) :
    Meter (V19UniformCollisionReadout.terminalCode I f C R n i L negate positive blank tape target entry t c) p.terminal := by
  unfold V19UniformCollisionReadout.terminalCode
  dsimp only
  split
  · exact (Meter.constant _ p.control).enlarge (Nat.le_add_right _ _)
  · split
    · exact Meter.constant _ p.terminal
    · exact (Meter.constant _ p.control).enlarge (Nat.le_add_right _ _)

def copySecondMeter (key : Index.Keys F n) (target : Bits (F.width n)) (memory : CopyMemory D n I f i w) :
    Meter (copySecond D n R I f i w choose active slots
      (V19UniformCollisionReadout.terminalCode I f C R n i L negate positive blank) key target memory)
      (secondCost (S I f) n R i p) := by
  unfold copySecond secondCost
  dsimp only
  apply (postKey D (S I f) n R choose active p i (V19KeyInjection.send I f n key) memory.1 memory.2.1).thenDo
  intro row
  cases row with
  | none => exact (Meter.constant _ p.control).enlarge (Nat.le_add_right _ _)
  | some row => exact readout I f R n p i L negate positive blank _ target _ row.transcript row.control

end Copy

section Public

open V19PendingSelection (decodePosition)
open private OwfCommit.V19OrderedArrival.answer_fits from V19OrderedArrival
open private OwfCommit.V19UniformCollisionPublic.choose OwfCommit.V19UniformCollisionPublic.copy
  OwfCommit.V19UniformCollisionPublic.active from V19UniformCollisionPublic

theorem sameCopy_bound (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (i : Fin (A.copies.count n))
    (w : ℕ) (p : Prices) (normal : A.normal n = true) :
    firstCost A n i w p + secondCost A n R i p ≤
      p.tape (A.copies.receiverCoins n) + p.tape w + 2*p.control +
        rounds A n R*p.recordedRound + p.terminal := by
  have limit : offset A n i ≤ rounds A n R := OwfCommit.V19OrderedArrival.answer_fits A n R i normal
  have split : (cut A n i+1)*p.recordedRound + p.recordedRound + (rounds A n R-offset A n i)*p.recordedRound =
      rounds A n R*p.recordedRound := by
    rw [← Nat.succ_mul,← Nat.add_mul]
    change (offset A n i + (rounds A n R-offset A n i))*p.recordedRound = _
    rw [Nat.add_sub_of_le limit]
  have rest := Nat.mul_le_mul_left (rounds A n R-offset A n i) p.native_le_recorded
  unfold firstCost secondCost
  omega

private def paddedStart {F : NativeTargetHash.Family} {n dim J budget : ℕ} {M : Fin J → Type}
    (p : Prices) (dummy : Bits (F.width n)) (start : (j : Fin J) → Program (Bits (F.width n) × M j) dim)
    (meter : ∀ j, Meter (start j) budget) :
    Meter (paddedFirst dummy start) (p.tape (Nat.clog 2 J)+(budget+p.control)) := by
  unfold paddedFirst
  apply (selectSlot dim (Nat.clog 2 J) p).thenDo
  intro label
  cases decodePosition J label with
  | none => exact (Meter.constant _ p.control).enlarge (Nat.le_add_left _ _)
  | some j => exact (meter j).thenDo fun out =>
      Meter.constant (Program.pure (out.1,(some ⟨j,out.2⟩ : Option (Sigma M))) dim) p.control

private def paddedResponse {F : NativeTargetHash.Family} {n dim J budget : ℕ} {M : Fin J → Type}
    (p : Prices) (answer : (j : Fin J) → M j → Program (Option (Bits (F.width n))) dim)
    (meter : ∀ j x, Meter (answer j x) budget) (label : V19OrderedSelection.Memory M) :
    Meter (paddedSecond (F := F) answer label) (p.control+budget) := by
  cases label with
  | none => exact (Meter.constant _ p.control).enlarge (Nat.le_add_right _ _)
  | some label =>
    rcases label with ⟨j,x⟩
    exact ⟨fun path => p.control + (meter j x).spent path,
      fun path => Nat.add_le_add_left ((meter j x).bounded path) _⟩

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n w : ℕ) (p : Prices)

private abbrev A := V19Grid.schedule I.wire f
private abbrev compCount := (A I f).componentsPred n+1
private abbrev repCount := (A I f).repetitionsPred n+1

def firstCeiling (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (w : ℕ) (p : Prices) : ℕ :=
  p.tape (A.copies.receiverCoins n) + (rounds A n R*p.recordedRound + (p.tape w+p.control))

def secondCeiling (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (p : Prices) : ℕ :=
  p.control+p.recordedRound+rounds A n R*p.nativeRound+p.terminal

def startBudget : ℕ := p.tape (Nat.clog 2 (compCount I f n)) +
  (p.tape (Nat.clog 2 (repCount I f n)) + (firstCeiling (A I f) n R w p+p.control)+p.control)

def responseBudget : ℕ := p.control + (p.control+secondCeiling (A I f) n R p)

def budget : ℕ := startBudget I f R n w p + responseBudget I f R n p

variable (D : Fin (compCount I f n) → Recording C)
  (slots : (c : Fin (compCount I f n)) → (D c).Memory → V19ScheduledRecorder.Lists F (A I f) n (2^w))
  (dummy : Bits (F.width n))

def startMeter (normal : (A I f).normal n = true) :
    Meter (V19UniformCollisionPublic.start I f C R n w D slots dummy) (startBudget I f R n w p) := by
  unfold V19UniformCollisionPublic.start startBudget
  apply paddedStart
  intro c
  apply paddedStart
  intro j
  let i := OwfCommit.V19UniformCollisionPublic.copy I f n c j
  have clock : cut (A I f) n i+1 ≤ rounds (A I f) n R := by
    have fits := OwfCommit.V19OrderedArrival.answer_fits (A I f) n R i normal
    change cut (A I f) n i + 1 + 1 ≤ rounds (A I f) n R at fits
    omega
  apply (copyFirstMeter (D c) I f R n p i w (OwfCommit.V19UniformCollisionPublic.choose I f C n w D slots c)
    (OwfCommit.V19UniformCollisionPublic.active I f n c) (slots c) dummy).enlarge
  unfold firstCost firstCeiling
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ clock) _) _

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n) (blank : Fin C.memory)

def responseMeter (key : Index.Keys F n) (target : Bits (F.width n)) (m : V19UniformCollisionPublic.Label I f C n w D) :
    Meter (V19UniformCollisionPublic.respond I f C R n w D slots L negate positive blank key target m)
      (responseBudget I f R n p) := by
  unfold V19UniformCollisionPublic.respond responseBudget
  apply paddedResponse
  intro c out
  apply paddedResponse
  intro j saved
  let i := OwfCommit.V19UniformCollisionPublic.copy I f n c j
  apply (copySecondMeter (D c) I f R n p i w (OwfCommit.V19UniformCollisionPublic.choose I f C n w D slots c)
    (OwfCommit.V19UniformCollisionPublic.active I f n c) (slots c) L negate positive blank key target saved).enlarge
  change secondCost (A I f) n R i p ≤ secondCeiling (A I f) n R p
  unfold secondCost secondCeiling
  have rest := Nat.mul_le_mul_right p.nativeRound (Nat.sub_le (rounds (A I f) n R) (offset (A I f) n i))
  omega

end Public

section Experiment

variable {F : NativeTargetHash.Family} {n c r : ℕ} {Q : Length F n}

/-- The external challenger supplies the key in between the two metered
programs. Its independent key generation is not an attacker operation. -/
def meteredGame (start : Meter Q.start c)
    (answer : ∀ key target m, Meter (Q.respond key target m) r) : PMF (Bool × ℕ) :=
  (start.report.run Q.initial).bind fun p =>
    (Index.keys F n).bind fun key =>
      ((answer key p.1.1.1 p.1.1.2).report.run p.2).map
        (fun out => (CompilerTarget.accepts (F.shiftedHash n key) p.1.1.1 out.1.1,p.1.2+out.1.2))

theorem meteredGame_agrees (start : Meter Q.start c)
    (answer : ∀ key target m, Meter (Q.respond key target m) r) :
    (meteredGame start answer).map Prod.fst = programGame Q := by
  unfold meteredGame programGame
  rw [← start.run_erase Q.initial,PMF.bind_map,PMF.map_bind]
  congr 1
  funext out
  rw [PMF.map_bind]
  apply congrArg ((Index.keys F n).bind)
  funext key
  rw [← (answer key out.1.1.1 out.1.1.2).run_erase out.2,PMF.map_comp,PMF.map_comp]
  rfl

theorem meteredGame_bound (start : Meter Q.start c)
    (answer : ∀ key target m, Meter (Q.respond key target m) r) (out : Bool × ℕ)
    (live : out ∈ (meteredGame start answer).support) : out.2 ≤ c+r := by
  obtain ⟨p,hp,next⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨key,_,final⟩ := (PMF.mem_support_bind_iff _ _ _).mp next
  obtain ⟨answerOut,ha,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp final
  have charges := congrArg Prod.snd eq
  rw [← charges]
  exact Nat.add_le_add (start.support_bound _ hp) ((answer key p.1.1.1 p.1.1.2).support_bound _ ha)

end Experiment

section Heavy

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19HeavyCollisionProgram.recording from V19HeavyCollisionProgram
open private OwfCommit.V19TrialDilation.memory_positive from V19TrialDilation

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (A I f).normal n = true} {sign : Bool}
  (Q : V19PublicModel.Recorder I f n normal sign) (w : ℕ) (width : Q.W = 2^w) (p : Prices)

private abbrev rule := V19Abort.rule I.wire f
private abbrev Qrec := OwfCommit.V19HeavyCollisionProgram.recording Q

/-- Observe the original collision bit and the realized path's weighted
primitive-call count in the same two-stage experiment. -/
def heavyMeter : PMF (Bool × ℕ) :=
  meteredGame (Q := V19UniformCollisionPublic.heavyCode Q w width)
    (startMeter I f Q.circuit (rule (I := I) (f := f)) n w p (Qrec Q)
      (fun _ x i l => x.lists i (Fin.cast width.symm l)) (fun _ => false) normal)
    (responseMeter I f Q.circuit (rule (I := I) (f := f)) n w p (Qrec Q)
      (fun _ x i l => x.lists i (Fin.cast width.symm l)) Q.reflects sign
      (OwfCommit.V19PublicModel.positive I f normal) ⟨0,OwfCommit.V19TrialDilation.memory_positive Q.circuit⟩)

theorem heavyMeter_agrees : (heavyMeter Q w width p).map Prod.fst = Q.collision := by
  exact (meteredGame_agrees (Q := V19UniformCollisionPublic.heavyCode Q w width) _ _).trans
    (V19UniformCollisionPublic.heavy_game Q w width)

theorem heavyMeter_bound (out : Bool × ℕ) (live : out ∈ (heavyMeter Q w width p).support) :
    out.2 ≤ budget I f (rule (I := I) (f := f)) n w p := by
  exact meteredGame_bound _ _ _ live

end Heavy

section Polynomial

open Filter
open private OwfCommit.V19HonestTapeCost.Poly OwfCommit.V19HonestTapeCost.Poly.add
  OwfCommit.V19HonestTapeCost.Poly.mul OwfCommit.V19HonestTapeCost.Poly.pow
  OwfCommit.V19HonestTapeCost.Poly.constant OwfCommit.V19HonestTapeCost.Poly.mono from V19HonestTapeCost

private abbrev Poly := OwfCommit.V19HonestTapeCost.Poly

def Prices.total (p : Prices) : ℕ := p.recordedRound+p.nativeRound+p.control+p.fairBit+p.terminal

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d) (R : PublicStop.Rule)

def fairWidth (n w : ℕ) : ℕ :=
  Nat.clog 2 (compCount I f n)+Nat.clog 2 (repCount I f n)+(A I f).copies.receiverCoins n+w

def publicBase (n : ℕ) : ℕ := fairWidth I f n 0+rounds (A I f) n R+12

theorem budget_expanded (n w : ℕ) (p : Prices) : budget I f R n w p =
    fairWidth I f n w*p.fairBit + rounds (A I f) n R*(p.recordedRound+p.nativeRound) +
      (10*p.control+p.recordedRound+p.terminal) := by
  unfold budget startBudget responseBudget firstCeiling secondCeiling Prices.tape fairWidth
  ring

theorem budget_le_public (n w : ℕ) (p : Prices) :
    budget I f R n w p ≤ (publicBase I f R n+w)*p.total := by
  have fair : p.fairBit ≤ p.total := by unfold Prices.total; omega
  have quantum : p.recordedRound+p.nativeRound ≤ p.total := by unfold Prices.total; omega
  have small : 10*p.control+p.recordedRound+p.terminal ≤ 12*p.total := by unfold Prices.total; omega
  have tally : publicBase I f R n+w = fairWidth I f n w+rounds (A I f) n R+12 := by
    unfold publicBase fairWidth
    omega
  rw [budget_expanded,tally,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ fair) (Nat.mul_le_mul_left _ quantum)) small

private theorem publicBase_polynomial (hash : Poly F.input) (image : Poly d) (key : Poly I.wire.width) :
    Poly (publicBase I f R) := by
  have base : Poly (fun n => n+1) := ⟨1,1,by simp⟩
  have param : Poly (fun n => n) := base.mono Nat.le_succ
  have root : Poly F.width := (param.mul hash).mono fun n =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses n))
  have copyPoly : Poly (fun n => (A I f).copies.count n) :=
    (((OwfCommit.V19HonestTapeCost.Poly.constant 8).mul (base.pow 6)).mul
      (root.add (OwfCommit.V19HonestTapeCost.Poly.constant 1))).mono (V19Grid.copiesBound I.wire f)
  have clog_le (x : ℕ) : Nat.clog 2 x ≤ x :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le
  have components : Poly (fun n => Nat.clog 2 (compCount I f n)) := copyPoly.mono fun n =>
    (clog_le _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have repetitions : Poly (fun n => Nat.clog 2 (repCount I f n)) := copyPoly.mono fun n =>
    (clog_le _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have tape : Poly (fun n => (A I f).copies.receiverCoins n) :=
    V19UniformHonestCalendar.receiverTapePolynomial I.wire f R hash image key
  have calendar : Poly (fun n => rounds (A I f) n R) :=
    OwfCommit.V19HonestTapeCost.Poly.mono (V19HonestTapeCost.protocolPolynomial I.wire f R hash image)
      (fun n => Nat.le_add_left _ _)
  unfold publicBase fairWidth
  simp only [Nat.add_zero]
  exact (((components.add repetitions).add tape).add calendar).add (OwfCommit.V19HonestTapeCost.Poly.constant 12)

/-- The prices of the gate implementations are separate inputs. The
protocol loop, all three selector widths and the whole local tape are
already bounded by the public schedule at every sufficiently large length. -/
theorem scheduled_budget_polynomial (hash : Poly F.input) (image : Poly d) (key : Poly I.wire.width)
    (k : ℕ) (w : ℕ → ℕ) (p : ℕ → Prices) (implementation : Poly (fun n => (p n).total))
    (width : ∀ᶠ n in atTop, 2^(w n) = V19PublicModelSchedule.trials I f n k) :
    ∃ c l : ℕ, ∀ᶠ n in atTop, budget I f R n (w n) (p n) ≤ c*(n+1)^l := by
  obtain ⟨b,j,baseBound⟩ := publicBase_polynomial I f R hash image key
  obtain ⟨g,e,prices⟩ := implementation
  obtain ⟨l,trials⟩ := V19PublicModelSchedule.polynomial I f hash k
  refine ⟨(b+1)*g,max j l+e,?_⟩
  filter_upwards [width,trials] with n width slots
  have root : V19PublicModelSchedule.trials I f n k ≤ (n+1)^l := by
    apply le_trans _ slots.1
    apply Nat.le_mul_of_pos_left
    change 0 < (2^Nat.clog 2 (compCount I f n))^2 * 2^Nat.clog 2 (repCount I f n)
    positivity
  have wBound : w n ≤ (n+1)^l := ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans_eq width).trans root
  have pBound : publicBase I f R n ≤ b*(n+1)^(max j l) :=
    (baseBound n).trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (Nat.le_add_left ..) (le_max_left _ _)))
  have wBound' := wBound.trans (Nat.pow_le_pow_right (Nat.le_add_left ..) (le_max_right j l))
  calc
    _ ≤ (publicBase I f R n+w n)*(p n).total := budget_le_public I f R n (w n) (p n)
    _ ≤ ((b+1)*(n+1)^(max j l))*(g*(n+1)^e) :=
      Nat.mul_le_mul (by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add pBound wBound') (prices n)
    _ = _ := by rw [pow_add]; ac_rfl

theorem scheduled_heavyMeter_polynomial (hash : Poly F.input) (image : Poly d) (key : Poly I.wire.width)
    (k : ℕ) (w : ℕ → ℕ) (p : ℕ → Prices) (implementation : Poly (fun n => (p n).total))
    (width : ∀ᶠ n in atTop, 2^(w n) = V19PublicModelSchedule.trials I f n k) :
    ∃ c l : ℕ, ∀ᶠ n in atTop,
      ∀ (normal : (A I f).normal n = true) (sign : Bool) (Q : V19PublicModel.Recorder I f n normal sign)
        (fits : Q.W = 2^(w n)) (out : Bool × ℕ),
        out ∈ (heavyMeter Q (w n) fits (p n)).support → out.2 ≤ c*(n+1)^l := by
  obtain ⟨c,l,bound⟩ := scheduled_budget_polynomial I f (V19Abort.rule I.wire f)
    hash image key k w p implementation width
  refine ⟨c,l,?_⟩
  filter_upwards [bound] with n bound
  intro normal sign Q fits out live
  exact (heavyMeter_bound Q (w n) fits (p n) out live).trans bound

end Polynomial

end
end OwfCommit.V19UniformCollisionCost
