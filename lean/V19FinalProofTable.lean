import V19FinalProofPlacement
import V19SlotProofFinalTarget
import V19RecordProofNative
import V19FinishProofServes

/-! Fixed-width schedule for the post-IH terminal. The last slot uses
a fixed public score and position to choose the witness decoder. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19MotionProof V19GaugeProof
open V19GaugeProof.Bank (Factors up label active slotRepair)
open V19SlotProofValid (start live size)
open V19SlotProofNested (Tag both)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofCompare (cost)
open V19SlotProofFinish (CoarseBits AcceptBit block coarseExact)
open V19SlotProofReport (state)
open V19SlotProofFinalController (Pair Terminal program)
open V19RecordProofKit (Kit)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open V19AdaptiveProofTrialData (Device Built Tagged)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul V19RoutineProofBit
open V19RoutineProofRelease V19RoutineProofGrowth V19RoutineProofLoop
open V19RoutineProofTable (Given)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (index lift room)
open V19ResponderProofData (Access Serves)
open V19CircuitProofPacket (cat)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep encodeStep)
open V19FlowProofSpec (record)


open V19ResponderProofLabel (code decode width)
open V19FinishProof (Scheme)
open V19ProtectedMiss (indicesAt)
open V19FlowProofPlan (Bounded)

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
  first y c h := (A.entry y c h).fields.terminal (code n b) (V19ResponderProofLabel.decode n b)
  last := (A.entry A.score A.first 0).fields.terminal (code n b) (V19ResponderProofLabel.decode n b)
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
  operation y c z := (V19GaugeProof.source (A.pair.first y c z).plan fuel).plan
  operationTime := duration fuel

theorem Table.fits (A : Table p j g k T m l s n b t fuel) : A.build.Fits :=
  ⟨A.stop, A.tape, A.seed, A.estimate.bound,
    fun y c z => (V19GaugeProof.source (A.pair.first y c z).plan fuel).bound⟩

def Table.scheme (A : Table p j g k T m l s n b t fuel) :
    Scheme (Bits n) m l (2^s) (2^widthAll p j g) k :=
  V19SlotProofFinalController.program A.build A.pair

theorem Table.bounds (A : Table p j g k T m l s n b t fuel) : A.scheme.Bounds :=
  V19SlotProofFinalController.bounds _ _ A.fits

def ticks (T t fuel : ℕ) :=
  T * (t + (1 + duration fuel)) +
    ((t + (1 + (1 + (1 + (1 + (repairTicks 3 1 1 fuel + 1)))))) + (t + 2))

theorem clock (A : Table p j g k T m l s n b t fuel) : A.scheme.time T = ticks T t fuel := rfl

variable {sites : ℕ} (A : Table p j g k T m l s n b t fuel) (pick : NativeIHSource.Choice T sites m)

def Table.run : V19FlowProofPlan.Plan (Option (Bits n)) (2^widthAll p j g) k :=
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
end OwfCommit.V19FinalProof
