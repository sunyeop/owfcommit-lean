import OwfCommit.Recording.SourceCircuit.Pair
import OwfCommit.Recording.SourceCircuit.Observe
import OwfCommit.Recording.SourceCircuit.Phase
import OwfCommit.Recording.SourceCircuit.Outcome

/-! The paired six-step read implements the two selected transition
matrices of the interpreted sender. -/
namespace OwfCommit.SourceCircuit
open SenderMemoryModel (Position protocol sender)
open RepairOperation (ipull)
open HeavyWitnessInstrument (fine)
open SenderMemoryPhysical (project)
open SenderMemoryDilation (entry system_entry)
open RowSynthesisMoments (phase)
open ClassicalInteraction Matrix PublicHashKey SenderMachine
open SecondReadout TwoPhaseCommitment NativeSenderOpening
open SenderMemoryActual (measured readWord prepareWord turned)
open SenderMemoryRow (Data start channel keep path Rotates Checks account)
open SenderMemoryReflect (rotation)
open SenderMemoryEffects (answerOf chosen obs)
open SenderMemoryDilation (implementation operation_blank)
open SenderMemoryScript (Script)
open ResponseSamplerLink (Final)
open MeasuredProgramPlan (eval)
open UniformCollisionReadout (rowCode)
open PhysicalReadout (system)
open EdgeDephasing (selectionProjector)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
attribute [local irreducible] ProtocolGrid.schedule RepairOperation.ipull HeavyWitnessInstrument.fine SenderMachine.operation
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {R : PublicStop.Rule} {n : ℕ} {i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)}
    {T : OpeningTest} (D : Row (ProtocolGrid.schedule I.wire f) R n i T)

theorem pairConsistent (b : Bool) (j : Fin T.dim) :
    D.pick b j = (D.accepted j && (D.pick true j == b)) := by
  simp only [Row.pick]
  cases D.accepted j <;> simp

theorem pairProduct (b : Bool) :
    selectionProjector (fun j => D.pick true j == b) *
      selectionProjector (fun j => D.accepted j == true) *
      SenderMemoryReflect.diag (phaseBit D) = pairStart D b := by
  unfold pairStart
  rw [phase_selected D]
  simp only [selectionProjector,SenderMemoryReflect.diag,XorHybrid.bitPhaseMatrix,
    diagonal_mul_diagonal]
  apply congrArg diagonal
  funext j
  rw [pairConsistent D b j]
  have aux (s a c : Bool) :
      ((if s then (1:ℂ) else 0) * if a == true then 1 else 0) * (RowSynthesisMoments.phase c : ℂ) =
        (if a && s then 1 else 0) * ((if c then -1 else 1) * if a then 1 else 0) := by
    cases s <;> cases a <;> cases c <;> simp [RowSynthesisMoments.phase]
  exact aux (D.pick true j == b) (D.accepted j) (phaseBit D j)


section Model
variable (H : Program) (p : Position I f H n) (U : Second I f H n i p) (pol : Bool)
local notation "M" => measured (protocol I f) H n p.transcript p.control
local notation "W" => readWord H n p.transcript p.control
local notation "Q" => prepareWord H n p.transcript p.control

def pairModel : PairData (width H n) (2^(W).env) where
  init := (W).blank
  U := rotation (W) (M).flag pol
  accepted := U.accepted
  pick := U.pick
  phase := phaseBit U
  target := true
  answer := tag true
  consistent := pairConsistent U

local notation "B" => pairModel H p U pol
local notation "z₀" => (0 : Fin (2^(W).env))
local notation "J₀" => entry (M) z₀
local notation "G₀" => InstrumentReflection.gates (M).actual (SenderMemoryDilation.realize (M) z₀) pol

theorem pair_turns (V : Bool → SenderMemoryScript.Row (width H n))
    (h : SenderMemoryTurn.Reflects (W) (M).flag pol true V) :
    ∀ b, Rotates (active B b) (V true) b := by
  intro b l size test
  have q := h true l size test
  unfold channel
  simpa only [active,pairModel,ite_true] using q

theorem pair_path (b : Bool) :
    path (active B b) b = pairMatrix U (M) pol b := by
  have beginning : start (active B b) b = pairStart U b := pairProduct U b
  rw [path,beginning]
  unfold channel keep pairMatrix
  dsimp only [pairModel,active]
  rw [turned]
  simp only [ite_true,Matrix.mul_assoc]
  rfl

def capture {A : Schedule} {R : PublicStop.Rule} {n : ℕ}
    {i : Fin (A.copies.count n)} {T : OpeningTest}
    (D : SecondReadout.Row A R n i T) {m : ℕ} {Y : Type} [Fintype Y]
    (G : PhysicalReadout.Dilation T.dim)
    (pre : OutputChannel.Channel m T.dim) (blank : Fin m)
    (post : Bool → Fin T.dim → Option Y) :=
  RecorderMarginals.readout (((fine D G).afterChannel pre).asInstrument blank)
    (fun x : Option (Bool × Fin (Row.space G)) =>
      x.bind fun y => post y.1 (Row.system G y.2))

def pairedRead (blank : Fin (memory H n)) :
    Instrument (Option (Bits (width H n+1))) (memory H n) :=
  capture U G₀ ((sender I f H n).prepare p.transcript p.control) blank (tag (p := width H n))

theorem measured_pair (blank : Fin (memory H n)) (S : Script (width H n) (width H n+1))
    (prepare : S.prepare = Q) (ok : PairChecks B S) (k : ℕ) (size : account S k)
    (test : Option (Bits (width H n+1)) → Bool) (none : test Option.none = false) :
    eval (SenderMemoryScript.run S k) 6 [] (obs test) =
      ipull (pairedRead H p U pol blank) (obs test) := by
  let pre := (sender I f H n).prepare p.transcript p.control
  rw [pair_eval B S ok size test none,prepare]
  simp only [pair_path H p U pol]
  exact (SenderCircuitLaw.prepare_pull (protocol I f) H n k p.transcript p.control _).trans
    (observable U (M) z₀ pol (operation_blank H n (.read n p.transcript p.control))
      pre blank (tag (p := width H n)) test none).symm

end Model
end
end OwfCommit.SourceCircuit
