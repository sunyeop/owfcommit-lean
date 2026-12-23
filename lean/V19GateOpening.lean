import V19MeasuredGateError
import V19FiniteGateSet

/-! Each registered NP opening operation is obtained by running a word
from initialized basis columns, with the same report decoding on both
sides. The public-prefix error ledger follows from these gate words. -/
namespace OwfCommit.V19GateOpening

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments RewindCircuit SimulatorCost
open V19InverterGateError V19NPApproximatePrefix V19NPApproximateOpening
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.NativeResponseSectors.insert_gram from NativeResponseSectors
open private OwfCommit.ProverResponseLaw.Response.scalarState from ProverResponseLaw

/-- The one-dimensional input to a state-preparation word. -/
def inputBlank : State 1 := OwfCommit.ProverResponseLaw.Response.scalarState

@[simp] theorem inputBlank_density : inputBlank.density = 1 := rfl

/-- The blank placement is a basis embedding. No amplitudes or additional
quantum operation can be supplied through the initialization. -/
structure Initialized (G H : GateSet) (d e : ℕ) where
  workspace : ℕ
  blank : Fin d ↪ Fin (e * workspace)
  source : List (Step G (e * workspace))
  emit : V19SZKApproximateWord.Substitution G H (e * workspace)

namespace Initialized

variable {G H : GateSet} {d e : ℕ} (L : Initialized G H d e)

def target : List (Step H (e * L.workspace)) := L.emit.decode L.source

def error : ℝ := L.emit.totalError L.source

def sourceColumns : Rect d (e * L.workspace) :=
  V19MeasuredGateError.initialized (ProverResponseLaw.insert L.blank) (V19MeasuredGateError.wordUnitary L.source)

def targetColumns : Rect d (e * L.workspace) :=
  V19MeasuredGateError.initialized (ProverResponseLaw.insert L.blank) (V19MeasuredGateError.wordUnitary L.target)

theorem source_isometry : L.sourceColumnsᴴ * L.sourceColumns = 1 :=
  V19MeasuredGateError.initialized_gram _ (OwfCommit.NativeResponseSectors.insert_gram L.blank) _

theorem target_isometry : L.targetColumnsᴴ * L.targetColumns = 1 :=
  V19MeasuredGateError.initialized_gram _ (OwfCommit.NativeResponseSectors.insert_gram L.blank) _

theorem close : ‖L.sourceColumns - L.targetColumns‖ ≤ L.error := by
  apply V19MeasuredGateError.initialized_error _ (OwfCommit.NativeResponseSectors.insert_gram L.blank)
  change ‖run L.source - run L.target‖ ≤ L.error
  rw [norm_sub_rev]
  exact L.emit.run_error L.source

theorem error_nonneg : 0 ≤ L.error := (norm_nonneg _).trans L.close

/-- Keep the rectangular output and discard the environment. -/
def prepare : PairedChannel d e :=
  V19MeasuredGateError.preparedPair e L.workspace L.sourceColumns L.targetColumns
    L.source_isometry L.target_isometry L.error L.close

@[simp] theorem prepare_error : L.prepare.error = 2 * L.error := rfl

end Initialized

/-- The environment records both the actual wire report and the next
classical controller. It may also report a public abort. -/
structure Send (G H : GateSet) (C : Type) (d : ℕ) where
  word : Initialized G H d d
  report : Fin word.workspace → Option (Message × C)

namespace Send

variable {G H : GateSet} {C : Type} {d : ℕ} (L : Send G H C d)

def ideal : Action C d := V19MeasuredGateError.action L.word.sourceColumns L.word.source_isometry L.report

def actual : Action C d := V19MeasuredGateError.action L.word.targetColumns L.word.target_isometry L.report

theorem close : ActionError L.ideal L.actual (2 * L.word.error) :=
  V19MeasuredGateError.action_error _ _ L.word.source_isometry L.word.target_isometry L.report _ L.word.close

end Send

structure Read (G H : GateSet) (d : ℕ) where
  word : Initialized G H d d
  flag : Fin word.workspace → Bool

namespace Read

variable {G H : GateSet} {d : ℕ} (L : Read G H d)

def ideal : Instrument Bool d :=
  V19MeasuredGateError.binaryReadout L.word.sourceColumns L.word.source_isometry L.flag

def actual : Instrument Bool d :=
  V19MeasuredGateError.binaryReadout L.word.targetColumns L.word.target_isometry L.flag

theorem close : ReadoutError (readEffect L.ideal true) (readEffect L.actual true) (2 * L.word.error) :=
  V19MeasuredGateError.readout_error _ _ L.word.source_isometry L.word.target_isometry L.flag _ L.word.close

end Read

/-- These identities register the actual instructions of the sender. Its
classical bit and witness labels are inherited unchanged by the ideal sender. -/
structure Sender (G H : GateSet) (B : Circuit) where
  initial : Initialized G H 1 B.memory
  send : ℕ → Transcript → B.Control → Send G H B.Control B.memory
  prepare : Transcript → B.Control → Initialized G H B.memory B.output
  readout : Transcript → B.Control → Read G H B.output
  initial_eq : evolve initial.prepare.actual inputBlank = B.initial
  send_eq : ∀ j t c, (send j t c).actual = B.send j t c
  prepare_eq : ∀ t c, (prepare t c).prepare.actual = B.prepare t c
  readout_eq : ∀ t c, (readout t c).actual = B.distinguish t c

namespace Sender

variable {G H : GateSet} {B : Circuit} (L : Sender G H B)

def ideal : Circuit := { B with
  initial := evolve L.initial.prepare.ideal inputBlank
  send := fun j t c => (L.send j t c).ideal
  prepare := fun t c => (L.prepare t c).prepare.ideal
  distinguish := fun t c => (L.readout t c).ideal }

/-- Bounds on the sums of primitive substitution errors before measuring. -/
structure Budget where
  send : ℝ
  readout : ℝ
  send_le : ∀ j t c, (L.send j t c).word.error ≤ send
  readout_le : ∀ t c, (L.readout t c).word.error ≤ readout

def toPrefix (J : Budget L) : SenderCode B where
  prepare t c := (L.prepare t c).prepare
  actualPrepare := L.prepare_eq
  readout t c := (L.readout t c).ideal
  readError := 2 * J.readout
  nonnegative := mul_nonneg (by norm_num)
    (((L.readout [] B.control).word.error_nonneg).trans (J.readout_le [] B.control))
  localRead t c := by
    rw [← L.readout_eq t c]
    intro ρ
    exact ((L.readout t c).close ρ).trans (mul_le_mul_of_nonneg_left (J.readout_le t c) (by norm_num))
  initial := evolve L.initial.prepare.ideal inputBlank
  send j t c := (L.send j t c).ideal
  initialError := 2 * L.initial.error
  sendError := 2 * J.send
  sendNonneg := mul_nonneg (by norm_num)
    (((L.send 0 [] B.control).word.error_nonneg).trans (J.send_le 0 [] B.control))
  initialClose := by
    rw [← L.initial_eq]
    exact L.initial.prepare.localError _
  sendClose j t c := by
    rw [← L.send_eq j t c]
    intro ρ future
    exact ((L.send j t c).close ρ future).trans (mul_le_mul_of_nonneg_left (J.send_le j t c) (by norm_num))

@[simp] theorem toPrefix_ideal (J : Budget L) : (L.toPrefix J).ideal = L.ideal := rfl

end Sender

section Registration

open ArgumentReduction Filter V19PublicModelAsymptotic

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C * (n+1)^k)
  (J : Interpreter) (key : V19Grid.KeyWire F) (f : FunctionFamily d) (G H : GateSet)

local notation "P" => V19PublicTheorem.protocol key f

/-- A uniform registration gives the measured interpretation of each target
word. Only exact ideal representation and primitive error sums are used. -/
structure Compilation where
  widths : ∀ A n, V19NPEncodedProgram.Widths (U.Control A n)
  workspace : ∀ A n, V19NPBinarySender.Workspace U gens A n
  program : U.Program → ℕ → J.Program
  bounds : ∀ A, ∀ᶠ n in atTop, V19NPEncodedProgram.Bounds U D gens key f A n (widths A n)
  reached : ∀ A, ∀ᶠ n in atTop, V19NPBinarySender.ReachedFits U D gens lengths key f A n
    (widths A n) (workspace A n)
  operations : ∀ A precision, ∀ᶠ n in atTop,
    ∃ (L : Sender G H (J.circuit P (program A precision) n)) (budget : Sender.Budget L) (opening : ℝ),
      Nonempty (V19NativeSenderEncoding.Encoding
        (V19NPBinarySender.circuit U D gens lengths key f A n (widths A n) (workspace A n))
        L.ideal) ∧
      0 ≤ opening ∧ (∀ t c, 2 * (L.prepare t c).error + 2 * budget.readout ≤ opening) ∧
      ((P).rounds n : ℝ) * (2 * budget.send) + opening + 2 * L.initial.error ≤ inversePower n precision

def Compilation.toPrefix (L : Compilation D U gens lengths J key f G H) :
    V19NPApproximatePrefix.Compilation D U gens lengths J key f where
  widths := L.widths
  workspace := L.workspace
  program := L.program
  bounds := L.bounds
  reached := L.reached
  operations A precision := by
    filter_upwards [L.operations A precision] with n data
    obtain ⟨sender, budget, opening, encoded, nonneg, localCost, total⟩ := data
    exact ⟨sender.toPrefix budget, opening, encoded, nonneg, localCost, total⟩

def Compilation.realization (L : Compilation D U gens lengths J key f G H) :
    V19NPPrecisionSoundness.Realization D U gens lengths J key f :=
  V19NPApproximatePrefix.Compilation.realization D U gens lengths J key f (L.toPrefix D U gens lengths J key f G H)

abbrev FixedCompilation := Compilation D U gens lengths J key f G V19FiniteGateSet.gates

end Registration

end
end OwfCommit.V19GateOpening
