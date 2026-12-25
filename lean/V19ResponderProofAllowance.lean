import V19ResponderProofCost
import V19SendProofUniform

/-! The common environment width may be increased freely after the sender and terminal have been budgeted. -/
namespace OwfCommit.V19ResponderProofAllowance

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19FairTapeMachine (WidthCode)
open V19IndexedWireHash (Code)
open V19TargetProofSchedule (Num)
open V19PrivateStopping
open V19KeyInjection (Tape)
open V19ResponderProofPost (total)
open ClassicalInteraction
open V19UniformSender (Program observer)
open V19EndProofEndpoint (cost cost_poly)
open V19HonestProofTraffic (Width traceSize)
open V19RecordProofCodec (Table)
set_option maxRecDepth 2800
attribute [local irreducible] V19Grid.schedule V19Abort.rule


open V19ResponderProofCost (Budget Last charge allowance)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : Secure f) (C : Code I) (W : WidthCode d) (A : Program)

structure Enough (n slots k : ℕ) : Prop where
  gates : A.gates.fuel n ≤ k
  one : 1 ≤ k
  width : V19UniformSender.width A n ≤ k
  final : ∃ b, Budget I f A n slots b ∧ ∀ z : Last I f n b, charge hf C W A z ≤ k

variable {hf C W A}

theorem Enough.mono {n slots k l : ℕ}
    (H : Enough hf C W A n slots k) (le : k ≤ l) : Enough hf C W A n slots l := by
  obtain ⟨b,B,L⟩ := H.final
  exact ⟨H.gates.trans le,H.one.trans le,H.width.trans le,b,B,fun z => (L z).trans le⟩

variable (hf C W A)
include hf C W A

theorem room {X : Type} {r n slots : X → ℕ} {u : X → Word}
    (fit : Fits r u) (R : Num r u r) (N : Num r u n) (S : Num r u slots) :
    ∃ k, Num r u k ∧ ∀ x, Enough hf C W A (n x) (slots x) (k x) := by
  obtain ⟨b,cap,_,B,D,lim⟩ := allowance hf C W A fit N S R
  obtain ⟨width,fuel,_,one⟩ := V19SendProofUniform.sizes A fit N
  refine ⟨_,plus fit (plus fit width one) (plus fit fuel D),fun x => ?_⟩
  refine ⟨?_,?_,?_,b x,B x,?_⟩
  · omega
  · omega
  · omega
  · intro z
    exact (lim x z).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))


end
end OwfCommit.V19ResponderProofAllowance

