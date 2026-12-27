import OwfCommit.Extraction.SenderMemory.Endpoint
import OwfCommit.Recording.ResponseSampler.Space
import OwfCommit.Recording.Controller.Codec
import OwfCommit.Hashing.TargetReduction.Schedule

/-! A common polynomial gate budget covers all possible terminal transcripts and does not depend on the chosen environment width. -/
namespace OwfCommit.ResponseSamplerCost

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open PublicHashKey (Index)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open TargetReductionSchedule (Num)
open PrivateStopping
open KeyInjection (Tape)
open ResponseSamplerPost (total)
open ClassicalInteraction
open SenderMachine (Program observer)
open SenderMemoryEndpoint (cost cost_poly)
open HonestImplementationTraffic (Width traceSize)
open RecorderControllerCodec (Table)
set_option maxRecDepth 2800
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

structure Budget (I : Index F) (f : FunctionFamily d) (A : Program) (n slots b : ℕ) : Prop where
  traffic : Width (ExchangeGrammar.rule I.wire f) n b
  table : RecorderControllerCodec.length ((ProtocolGrid.schedule I.wire f).copies.count n) slots (F.width n) ≤ b
  observer : (SenderMachine.observer A).fuel n ≤ b

structure Last (I : Index F) (f : FunctionFamily d) (n b : ℕ) where
  i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)
  tape : Tape (ProtocolGrid.schedule I.wire f) n
  candidate : Bits (F.width n)
  entry : Option (Bits (F.width n))
  transcript : Transcript
  ctrl : Message
  sign : Bool
  pos : 1 ≤ n
  valid : (ExchangeGrammar.rule I.wire f).valid n transcript = true
  length : transcript.length ≤ total (ProtocolGrid.schedule I.wire f) n (ExchangeGrammar.rule I.wire f)
  short : ctrl.length ≤ b

variable (hf : Secure f) (C : Code I) (W : WidthCode d) (A : Program)

def charge {n b : ℕ} (z : Last I f n b) :=
  cost hf C W A n z.i z.tape z.candidate z.entry z.transcript z.ctrl z.sign z.pos

variable {X : Type} {r n slots b : X → ℕ} {u : X → Word}
    (h : Fits r u) (N : Num r u n)

include hf C W A h N

theorem space (U : Num r u slots) :
    ∃ b : X → ℕ, Poly r b ∧ ∀ x, Budget I f A (n x) (slots x) (b x) := by
  obtain ⟨T,poly,traffic⟩ := HonestImplementationTraffic.limits hf C W
  have count := (HonestImplementationPrograms.build f C W h N).count
  have width := (IndexedHashCircuitEval.widths C h N).2.1
  have table := times h count (times h U (plus h width (number h 1)))
  have t := poly.compose (a := n) (size h N)
  refine ⟨_,(t.add (size h table)).add ((size h N).fuel (observer A)),fun x => ?_⟩
  constructor
  · intro a
    obtain ⟨L,R⟩ := traffic (n x) a
    exact ⟨fun m ok => ((L m ok).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _),
      fun m r ok => ((R m r ok).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)⟩
  · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · exact Nat.le_add_left _ _

theorem calls (B : Poly r b) (fit : ∀ x, Budget I f A (n x) (slots x) (b x)) :
    Poly (fun y : Σ x, Last I f (n x) (b x) => r y.1)
      (fun y => charge hf C W A y.2) := by
  let p := fun y : Σ x, Last I f (n x) (b x) => y.1
  have H := HonestImplementationPrograms.build f C W h N
  have G := (IndexedHashCircuitEval.widths C h N).2.1
  have trace := ((size h H.total).mul (((const r 4).mul B).add (const r 3))).add (const r 1)
  refine cost_poly hf C W A (n := fun y => n (p y))
    (fun y => y.2.i) (fun y => y.2.tape) (fun y => y.2.candidate) (fun y => y.2.entry)
    (fun y => y.2.transcript) (fun y => y.2.ctrl) (fun y => y.2.sign) (fun y => y.2.pos)
    ((size h N).restrict p) ?_ ?_ ((size h G).restrict p) ?_ ?_

  · exact ((size h H.count).restrict p).mono (fun y => y.2.i.isLt.le)
  · exact ((size h H.recvCoins).restrict p).mono (fun _ => List.length_ofFn.le)
  · exact (trace.restrict p).mono (fun y => traceSize (fit (p y)).traffic y.2.valid y.2.length)
  · exact (B.restrict p).mono (fun y => y.2.short)

theorem allowance (U : Num r u slots) (R : Num r u r) :
    ∃ b cap : X → ℕ, Poly r b ∧ (∀ x, Budget I f A (n x) (slots x) (b x)) ∧
      Num r u cap ∧ ∀ x, ∀ y : Last I f (n x) (b x), charge hf C W A y ≤ cap x := by
  obtain ⟨b,B,fit⟩ := space hf C W A h N U
  obtain ⟨a,l,le⟩ := calls hf C W A h N B fit
  exact ⟨b,_,B,fit,times h (number h a) (power h (plus h R (number h 1)) l),
    fun x y => le ⟨x,y⟩⟩


end
end OwfCommit.ResponseSamplerCost
