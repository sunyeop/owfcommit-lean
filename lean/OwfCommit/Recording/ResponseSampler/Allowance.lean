import OwfCommit.Recording.ResponseSampler.Cost
import OwfCommit.Opening.SenderCircuit.Uniform

/-! The common environment width may be increased freely after the sender and terminal have been budgeted. -/
namespace OwfCommit.ResponseSamplerAllowance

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


open ResponseSamplerCost (Budget Last charge allowance)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : Secure f) (C : Code I) (W : WidthCode d) (A : Program)

structure Enough (n slots k : ℕ) : Prop where
  gates : A.gates.fuel n ≤ k
  one : 1 ≤ k
  width : SenderMachine.width A n ≤ k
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
  obtain ⟨width,fuel,_,one⟩ := SenderCircuitUniform.sizes A fit N
  refine ⟨_,plus fit (plus fit width one) (plus fit fuel D),fun x => ?_⟩
  refine ⟨?_,?_,?_,b x,B x,?_⟩
  · omega
  · omega
  · omega
  · intro z
    exact (lim x z).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))


end
end OwfCommit.ResponseSamplerAllowance
