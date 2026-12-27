import OwfCommit.Recording.ResponseSampler.Chain
import OwfCommit.Recording.ResponseSampler.Clock

/-! The classical controller computes all three parts of one recorded send. -/
namespace OwfCommit.ResponseSamplerEmit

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
open ResponseSamplerData ResponseSamplerCompose
open ResponseSamplerOption (encode)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerDriver
open ClassicalInteraction NativeSenderOpening
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open WordAlgorithmScan (wrap project)
open GraphWire (frame)
open ResponseSamplerCodec (Codec)
open ResponseSamplerOption (byCode failed present)
set_option maxRecDepth 2400
open ResponseSamplerClock (Clock)
open ResponseSamplerChain (chain branchMap)

variable {X : Type} {r n d k j : X → ℕ} {u : X → Word}
    {C : X → Circuit} {M : X → Type} {a : ∀ x, Codec (C x) (M x)}
    {P : ∀ x, Driver (C x) (M x) (d x) (k x)}
    {y : ∀ x, Record (C x) (M x)}
    (A : Clock r u P a n) (fit : Fits r u) (lt : ∀ x, j x < n x)
    (J : Computes r u (digits j)) (Y : Computes r u (fun x => (a x).state (y x)))
include A fit lt J Y


theorem captureSend :
    Serves r u (fun x => before (P x) (j x) (y x))
      (fun x => (P x).captureTime + (P x).sendTime) (fun x => encode (a x).out) := by
  obtain ⟨T,B,L⟩ := ResponseSamplerCodec.state (a := a) (y := y) fit Y
  have pre := A.capture id j _ _ _ (Access.same fit) lt J T B L
  have send := A.send id j _ _ (Access.same fit) lt J T B
  unfold before
  apply chain _ pre A.width A.captureTime
  · exact failed fit
  intro Z s v p m H M
  dsimp only
  apply ResponseSamplerChain.lift (fun z e => (e.1,e.2,m z)) H.fit (send.pull H)
  intro U q w g o G E
  have pack := ResponseSamplerCodec.sent (a := fun i => a (p (g i))) (p := o) G.fit E
  exact ResponseSamplerCodec.pack (a := fun i => a (p (g i)))
    (e := fun i => ((o i).1,(o i).2,m (g i))) G.fit pack.1 pack.2 (G.get M)

theorem all :
    Serves r u (fun x => emit (P x) (j x) (y x))
      (fun x => (P x).block) (fun x => encode (a x).out) := by
  have first := captureSend (y := y) A fit lt J Y
  have T := (ResponseSamplerCodec.state (a := a) (y := y) fit Y).1
  unfold emit Driver.block
  apply chain _ first A.width (plus fit A.captureTime A.sendTime)
  · exact failed fit
  intro Z s v p e H E
  obtain ⟨B,C,L⟩ := ResponseSamplerCodec.unpack (a := fun z => a (p z)) (e := e) H.fit E
  have after := A.post p _ _ _ _ _ H (fun i => lt (p i)) (H.get J) (H.get T) B C L
  dsimp only
  apply ResponseSamplerChain.lift (fun z m => ((e z).1,(e z).2.1,m)) H.fit after
  intro U q w g o G O
  exact ResponseSamplerCodec.pack (a := fun i => a (p (g i)))
    (e := fun i => ((e (g i)).1,(e (g i)).2.1,o i)) G.fit (G.get B) (G.get C) O


end
end OwfCommit.ResponseSamplerEmit
