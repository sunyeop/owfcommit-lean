import OwfCommit.Arguments.OpeningDevices.Placement
import OwfCommit.Recording.TrialWires.FinalTarget
import OwfCommit.Recording.Controller.Native
import OwfCommit.Extraction.CandidateCheck.Serves

/-! Fixed-width schedule for the post-IH terminal. The last slot uses
a fixed public score and position to choose the witness decoder. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction RepairOperation TrialSubspace
open TrialSubspace.Bank (Factors up label active slotRepair)
open TrialWireValid (start live size)
open TrialWireNested (Tag both)
open TrialWireLayout (Recorded wires)
open TrialWireCompare (cost)
open TrialWireFinish (CoarseBits AcceptBit block coarseExact)
open TrialWireReport (state)
open TrialWireFinalController (Pair Terminal program)
open RecorderControllerKit (Kit)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open AdaptiveTrialData (Device Built Tagged)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmBit
open WordAlgorithmRelease WordAlgorithmGrowth WordAlgorithmLoop
open WordAlgorithmTable (Given)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (index lift room)
open ResponseSamplerData (Access Serves)
open GateArithmeticPacket (cat)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open MeasuredProgramSpec (record)


open ResponseSamplerLabel (code decode width)
open CandidateCheck (Scheme)
open ProtectedMiss (indicesAt)
open MeasuredProgramPlan (Bounded)

abbrev widthAll (p j g : ℕ) := p+j+2+(g+2)

structure Table (p j g k T m l s n b t fuel : ℕ) where
  positionBits : ℕ
  positionEq : 2^positionBits = T
  slotBits : ℕ
  slotEq : 2^slotBits = m
  estimate : Run (Option (Fin l)) (2^widthAll p j g) k t
  entry : Fin l → Fin m → Fin (2^s) → Placement p j g (width n b) n k
  score : Fin l
  first : Fin m
  target : Fin (indicesAt n) → Bool
  room : widthAll p j g ≤ k
  seed : s ≤ k
  stop : positionBits ≤ k
  tape : T*slotBits ≤ k

variable {p j g k T m l s n b t fuel : ℕ}

def Table.pair (A : Table p j g k T m l s n b t fuel) :
    Pair (indicesAt n) (2^b) (widthAll p j g) k n l m (2^s) where
  first y c h := (A.entry y c h).fields.terminal (code n b) (ResponseSamplerLabel.decode n b)
  last := (A.entry A.score A.first 0).fields.terminal (code n b) (ResponseSamplerLabel.decode n b)
  target := A.target
  fuel := fuel
  room := A.room

def Table.build (A : Table p j g k T m l s n b t fuel) :
    Build T m l (2^s) (widthAll p j g) k where
  positionBits := A.positionBits
  positionEq := A.positionEq
  slotBits := A.slotBits
  slotEq := A.slotEq
  seedBits := s
  seedEq := rfl
  estimate := A.estimate.plan
  estimateTime := t
  operation y c z := (TrialSubspace.source (A.pair.first y c z).plan fuel).plan
  operationTime := duration fuel

theorem Table.fits (A : Table p j g k T m l s n b t fuel) : A.build.Fits :=
  ⟨A.stop, A.tape, A.seed, A.estimate.bound,
    fun y c z => (TrialSubspace.source (A.pair.first y c z).plan fuel).bound⟩

def Table.scheme (A : Table p j g k T m l s n b t fuel) :
    Scheme (Bits n) m l (2^s) (2^widthAll p j g) k :=
  TrialWireFinalController.program A.build A.pair

theorem Table.bounds (A : Table p j g k T m l s n b t fuel) : A.scheme.Bounds :=
  TrialWireFinalController.bounds _ _ A.fits

def ticks (T t fuel : ℕ) :=
  T * (t + (1 + duration fuel)) +
    ((t + (1 + (1 + (1 + (1 + (repairTicks 3 1 1 fuel + 1)))))) + (t + 2))

theorem clock (A : Table p j g k T m l s n b t fuel) : A.scheme.time T = ticks T t fuel := rfl

variable {sites : ℕ} (A : Table p j g k T m l s n b t fuel) (pick : NativeIHSource.Choice T sites m)

def Table.run : MeasuredProgramPlan.Plan (Option (Bits n)) (2^widthAll p j g) k :=
  A.scheme.plan pick

theorem Table.bounded : Bounded (A.run pick) (ticks T t fuel) :=
  A.scheme.bounded A.bounds pick

theorem tick_code {X : Type} {r T t fuel : X → ℕ} {u : X → Word} (fit : Fits r u)
    (N : Computes r u (digits T)) (M : Computes r u (digits t))
    (F : Computes r u (digits fuel)) : Computes r u (digits fun x => ticks (T x) (t x) (fuel x)) := by
  have one := number fit 1
  have stride := plus fit M (plus fit one (cycle_time fit F))
  have localTime := plus fit one (plus fit one (plus fit one (plus fit (repair_time fit F) one)))
  exact plus fit (times fit N stride) (plus fit (plus fit M (plus fit one localTime))
    (plus fit M (number fit 2)))

end
end OwfCommit.OpeningDevice
