import OwfCommit.Recording.ResponseSampler.Range

/-! Each enabled round fits the common register and preserves the transcript bounds needed at readout. -/
namespace OwfCommit.ResponseSamplerSafe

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
open ResponseSamplerLocal (bounded_constant bounded_map bounded_bind bounded_bind_of_output)
open ResponseSamplerSpace (prefixValid suffixValid emitted arrival answer)


structure Safe (P : Driver C M d k) (a : Codec C M) (A : Schedule)
    (R : PublicStop.Rule) (n b : ℕ) : Prop where
  limits : Limits P a R n b
  capture : ∀ j, j < total A n R → ∀ y : Record C M, Valid a R n b j (some y) →
    Bounded (P.capture j y.1 y.2.1 y.2.2) P.captureTime
  send : ∀ j, j < total A n R → ∀ y : Record C M, Valid a R n b j (some y) →
    Bounded (P.send j y.1 y.2.1) P.sendTime
  post : ∀ j, j < total A n R → ∀ y : Record C M, Valid a R n b j (some y) →
    ∀ h e, (before P j y).output h = some e →
    Bounded (P.post j y.1 e.1 e.2.1 e.2.2) P.postTime

variable (H : Safe P a A R n b)
include H

theorem ready (lt : j < total A n R) (y : Record C M) (V : Valid a R n b j (some y)) :
    Bounded (emit P j y) P.block := by
  have early : Bounded (before P j y) (P.captureTime+P.sendTime) := by
    apply bounded_bind _ _ _ (H.capture j lt y V)
    rintro (_|m)
    · exact bounded_constant _ _
    · exact bounded_map _ _ _ (H.send j lt y V)
  apply bounded_bind_of_output _ _ _ early
  intro h _
  cases eq : (before P j y).output h with
  | none => exact bounded_constant _ _
  | some e => exact bounded_map _ _ _ (H.post j lt y V h e eq)

variable (choose : Select A n M) (active : Active A n) (z : Tape A n)
    {o : Option (Record C M)}

theorem front (m : M) (le : j ≤ total A n R) :
    Bounded (earlierSteps P A n R choose active z m j) (j*P.block) := by
  induction j with
  | zero => exact bounded_constant _ _
  | succ j ih =>
    rw [earlierSteps,Nat.succ_mul]
    apply bounded_bind_of_output _ _ _ (ih (by omega))
    intro h _
    have V := prefixValid H.limits choose active z m j h
    cases eq : (earlierSteps P A n R choose active z m j).output h with
    | none => exact bounded_constant _ _
    | some y =>
      rw [eq] at V
      exact bounded_map _ _ _ (ready H le y V)

theorem back {l : ℕ} (V : Valid a R n b l o) (le : l+j ≤ total A n R) :
    Bounded (ResponseSamplerSequence.tail P A n R z o l j) (j*P.sendTime) := by
  induction j with
  | zero => exact bounded_constant _ _
  | succ j ih =>
    rw [ResponseSamplerSequence.tail,Nat.succ_mul]
    apply bounded_bind_of_output _ _ _ (ih (by omega))
    intro h _
    have K := suffixValid H.limits z V j h
    cases eq : (ResponseSamplerSequence.tail P A n R z o l j).output h with
    | none => exact bounded_constant _ _
    | some y =>
      rw [eq] at K
      exact H.send _ le y K

variable (i : Fin (A.copies.count n)) (rest : Rest A n i)
    (ok : offset A n i ≤ total A n R)

include ok in
theorem setup (m : M) :
    Bounded (beginAt P A n R choose active i rest m) ((boundary A n i+1)*P.block) := by
  have strong : boundary A n i < total A n R := (Nat.le_succ _).trans_lt ok
  let z := inject A n i (fun _ => false) rest
  unfold beginAt
  rw [Nat.succ_mul]
  apply bounded_bind_of_output _ _ _ (front H choose active z m strong.le)
  intro h _
  have V := prefixValid H.limits choose active z m (boundary A n i) h
  cases eq : (earlierSteps P A n R choose active z m (boundary A n i)).output h with
  | none => exact bounded_constant _ _
  | some y =>
    rw [eq] at V
    exact bounded_map _ _ _ (ready H strong y V)

def Pending (a : Codec C M) (j b : ℕ) (m : Saved C M) :=
  m.1.length ≤ j ∧ (a.control m.2.2.1).length ≤ b

theorem pending (m : M) {p : Saved C M} {h : List (Bits k)}
    (eq : (beginAt P A n R choose active i rest m).output h = some p) :
    Pending a (boundary A n i) b p := by
  let t := inject A n i (fun _ => false) rest
  let j := boundary A n i
  let g := h.take (j*P.block)
  let l := h.drop (j*P.block)
  change (mask P j ((earlierSteps P A n R choose active t m j).output g)).output l = some p at eq
  have V := prefixValid H.limits choose active t m j g
  cases e : (earlierSteps P A n R choose active t m j).output g with
  | none => rw [e] at eq; contradiction
  | some y =>
    rw [e] at V eq
    simp only [mask,ResponseSamplerLocal.map,Option.map_eq_some_iff] at eq
    obtain ⟨p,hp,rfl⟩ := eq
    exact ⟨(V y rfl).2.1,emitted H.limits j y l hp⟩

include ok

theorem after {q : Saved C M} (key : Bits (A.setup n).keyWidth)
    (B : Pending a (boundary A n i) b q) :
    Bounded (post P A n R choose active i key rest q) (ResponseSamplerPost.postTime P A n R i) ∧
      ∀ h, Valid a R n b (total A n R) ((post P A n R choose active i key rest q).output h) := by
  let t := inject A n i key rest
  let start := ResponseSamplerRoute.reply A n R t q.1 q.2
  have V : Valid a R n b (answerAt A n i) start := answer (e := q.2) t B.1 B.2
  have fst : Bounded (arrive P A n R choose active t i start) P.block := by
    cases e : start with
    | none => exact bounded_constant _ _
    | some y =>
      rw [e] at V
      exact bounded_map _ _ _ (ready H ok y V)
  have sum : offset A n i + later A n R i = total A n R := Nat.add_sub_of_le ok
  constructor
  · refine bounded_bind_of_output (s := later A n R i * P.sendTime) _ _
      (fun o => ResponseSamplerSequence.tail P A n R t o (offset A n i) (later A n R i)) fst ?_
    intro h _
    exact back H t (arrival H.limits choose active t i V h) sum.le
  · intro h
    have L := suffixValid H.limits t
      (arrival H.limits choose active t i V (h.take P.block)) (later A n R i) (h.drop P.block)
    rw [sum] at L
    exact L


end
end OwfCommit.ResponseSamplerSafe
