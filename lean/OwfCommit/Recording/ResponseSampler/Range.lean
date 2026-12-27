import OwfCommit.Recording.ResponseSampler.Space
import OwfCommit.Recording.ResponseSampler.Loop

/-! A polynomial scratch bound also holds for the suffix loop on arbitrary initial records. -/
namespace OwfCommit.ResponseSamplerRange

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
open PrivateStopping (Active wire)
open TwoPhaseCommitment (Schedule)
open KeyInjection (Tape Rest inject)
open ResponseSamplerRoute (Select reply earlier arriving)
open ResponseSamplerRound (step native arrive mask)
open ResponseSamplerSequence (earlierSteps initial beginAt tail)
open ResponseSamplerPost (total offset later post)
open HonestImplementationTraffic (Width traceSize)
open PreKeyExecution (boundary)

variable {C : Circuit} {M : Type} {d k : ℕ} {P : Driver C M d k}
    {A : Schedule} {R : PublicStop.Rule} {n j b : ℕ} {a : Codec C M}
open ResponseSamplerSpace (Limits Valid capacity)
open ResponseSamplerLoop (loop atTick)
open BranchExecution (answerAt)
open WordAlgorithmGather (size_record)


variable (P A n R)
    (choose : Select A n M) (active : Active A n) (z : Tape A n)

theorem front (m : M) (j : ℕ) :
    earlierSteps P A n R choose active z m j =
      loop (some (initial C m)) P.block (step P A n R choose active z) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [earlierSteps,loop,ih]

theorem back (o : Option (Record C M)) (l j : ℕ) :
    ResponseSamplerSequence.tail P A n R z o l j =
      loop o P.sendTime (fun i => native P A n R z (l+i)) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ResponseSamplerSequence.tail,loop,ih]

variable {P A n R choose active z} (H : Limits P a R n b) {o : Option (Record C M)}

include H

theorem newRow (h : List (Bits k)) (pos : ∀ y, o = some y → y.1.length ≤ j) (l : ℕ) :
    Valid a R n b (j+1) ((native P A n R z l o).output h) := by
  cases o with
  | none => exact fun _ h => nomatch h
  | some y =>
    simp only [native,ResponseSamplerLocal.map]
    cases eq : (P.send l y.1 y.2.1).output h with
    | none => exact fun _ h => nomatch h
    | some e =>
      exact ResponseSamplerSpace.answer (e := (e.1,e.2,y.2.2)) z (pos y rfl)
        (H.send _ _ _ _ e eq)

theorem laterRow (l j : ℕ) (h : List (Bits k)) :
    Valid a R n b ((encode a.state o).length+(j+1))
      ((ResponseSamplerSequence.tail P A n R z o l (j+1)).output h) := by
  induction j generalizing h with
  | zero =>
    rw [ResponseSamplerSequence.tail]
    apply newRow H
    intro y eq
    change o = some y at eq
    rw [eq]
    simp only [encode,List.length_cons,Codec.state,List.length_append,
      GraphWire.frame_length,size_record]
    omega
  | succ j ih =>
    rw [ResponseSamplerSequence.tail]
    apply newRow H
    intro y eq
    exact (ih _ y eq).2.1

theorem frontRoom (m : M) (h : List (Bits k)) {L : ℕ} (le : j ≤ L) :
    (encode a.state (atTick (some (initial C m)) P.block (step P A n R choose active z) h j)).length ≤
      capacity b L := by
  rw [atTick,← front]
  exact ResponseSamplerSpace.size H (ResponseSamplerSpace.prefixValid H choose active z m j _) le

theorem backRoom (l : ℕ) (h : List (Bits k)) {L : ℕ} (le : j ≤ L) :
    (encode a.state (atTick o P.sendTime (fun i => native P A n R z (l+i)) h j)).length ≤
      (encode a.state o).length + capacity b ((encode a.state o).length+L) := by
  rw [atTick,← back]
  cases j with
  | zero => exact Nat.le_add_right _ _
  | succ j =>
    exact (ResponseSamplerSpace.size H (laterRow H l j _)
      (Nat.add_le_add_left le _)).trans (Nat.le_add_left _ _)


end
end OwfCommit.ResponseSamplerRange
