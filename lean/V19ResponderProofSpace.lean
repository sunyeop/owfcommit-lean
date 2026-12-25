import V19ResponderProofCodec
import V19ResponderProofPost
import V19HonestProofTraffic

/-! Arbitrary environment strings still generate short valid transcripts on every surviving branch. -/
namespace OwfCommit.V19ResponderProofSpace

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
open V19ResponderProofData V19ResponderProofCompose
open V19ResponderProofOption (encode)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofDriver
open ClassicalInteraction NativeSenderOpening
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19RoutineProofScan (wrap project)
open GraphWire (frame)
open V19ResponderProofCodec (Codec)
open V19ResponderProofOption (byCode failed present)
set_option maxRecDepth 2400
open V19PrivateStopping (Active wire)
open TwoPhaseCommitment (Schedule)
open V19KeyInjection (Tape Rest inject)
open V19ResponderProofRoute (Select reply earlier arriving)
open V19ResponderProofRound (step native arrive mask)
open V19ResponderProofSequence (earlierSteps initial beginAt tail)
open V19ResponderProofPost (total offset later post)
open V19HonestProofTraffic (Width traceSize)
open V19PreKeyExecution (boundary)

variable {C : Circuit} {M : Type} {d k : ℕ} {P : Driver C M d k}
    {A : Schedule} {R : PublicStop.Rule} {n j b : ℕ} {a : Codec C M}


structure Limits (P : Driver C M d k) (a : Codec C M) (R : PublicStop.Rule) (n b : ℕ) : Prop where
  traffic : Width R n b
  memory : ∀ m, (a.memory m).length ≤ b
  initial : (a.control C.control).length ≤ b
  send : ∀ j t c h e, (P.send j t c).output h = some e → (a.control e.2).length ≤ b

def Valid (a : Codec C M) (R : PublicStop.Rule) (n b j : ℕ)
    (o : Option (Record C M)) : Prop :=
  ∀ y, o = some y → R.valid n y.1 = true ∧ y.1.length ≤ j ∧ (a.control y.2.1).length ≤ b

def capacity (b j : ℕ) := 2*(j*(4*b+3)+1)+1+(2*b+1+b)+1

theorem poly {X : Type} {r m p : X → ℕ} (B : Poly r m) (J : Poly r p) :
    Poly r (fun x => capacity (m x) (p x)) :=
  let trace := (J.mul (((const r 4).mul B).add (const r 3))).add (const r 1)
  ((((const r 2).mul trace).add (const r 1)).add
    ((((const r 2).mul B).add (const r 1)).add B)).add (const r 1)

variable (H : Limits P a R n b)
include H

theorem size {o : Option (Record C M)} (V : Valid a R n b j o) {u : ℕ} (le : j ≤ u) :
    (encode a.state o).length ≤ capacity b u := by
  cases o with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some y =>
    obtain ⟨T,L,K⟩ := V y rfl
    have A := traceSize H.traffic T (L.trans le)
    have B := H.memory y.2.2
    simp only [encode,List.length_cons,Codec.state,Codec.fields,List.length_append,
      GraphWire.frame_length,capacity]
    omega

theorem first (m : M) : Valid a R n b 0 (some (initial C m)) := by
  rintro _ ⟨⟩
  exact ⟨rfl,le_rfl,H.initial⟩

theorem emitted (j : ℕ) (y : Record C M) (h : List (Bits k)) {e : Emitted C M}
    (eq : (emit P j y).output h = some e) : (a.control e.2.1).length ≤ b := by
  let g := h.take (P.captureTime+P.sendTime)
  have early (z : Emitted C M) (E : (before P j y).output g = some z) :
      (a.control z.2.1).length ≤ b := by
    simp only [before,V19ResponderProofLocal.bind] at E
    cases h₀ : (P.capture j y.1 y.2.1 y.2.2).output (g.take P.captureTime) with
    | none => rw [h₀] at E; contradiction
    | some v =>
      rw [h₀] at E
      simp only [V19ResponderProofLocal.map,Option.map_eq_some_iff] at E
      obtain ⟨x,send,rfl⟩ := E
      exact H.send _ _ _ _ x send
  simp only [emit,V19ResponderProofLocal.bind] at eq
  cases h₁ : (before P j y).output g with
  | none => simp only [g] at h₁; rw [h₁] at eq; contradiction
  | some z =>
    have bound := early z h₁
    simp only [g] at h₁
    rw [h₁] at eq
    simp only [V19ResponderProofLocal.map,Option.map_eq_some_iff] at eq
    obtain ⟨m,_,rfl⟩ := eq
    exact bound

omit H in
theorem answer {t : Transcript} {e : Emitted C M} (z : Tape A n)
    (L : t.length ≤ j) (B : (a.control e.2.1).length ≤ b) :
    Valid a R n b (j+1) (reply A n R z t e) := by
  unfold V19ResponderProofRoute.reply
  dsimp only
  split
  · rename_i h
    rintro y hy
    cases hy
    exact ⟨h,by simp [L],B⟩
  · exact fun _ h => nomatch h

variable {o : Option (Record C M)} (choose : Select A n M) (active : Active A n) (z : Tape A n)

theorem previous (V : Valid a R n b j o) (h : List (Bits k)) :
    Valid a R n b (j+1) ((step P A n R choose active z j o).output h) := by
  cases o with
  | none => exact fun _ h => nomatch h
  | some y =>
    simp only [step,V19ResponderProofLocal.map]
    cases eq : (emit P j y).output h with
    | none => exact fun _ h => nomatch h
    | some e =>
      rw [earlier]
      split
      · exact answer (e := e) z (V y rfl).2.1 (emitted H _ _ _ eq)
      · exact fun _ h => nomatch h

theorem ordinary (V : Valid a R n b j o) (h : List (Bits k)) :
    Valid a R n b (j+1) ((native P A n R z j o).output h) := by
  cases o with
  | none => exact fun _ h => nomatch h
  | some y =>
    simp only [native,V19ResponderProofLocal.map]
    cases eq : (P.send j y.1 y.2.1).output h with
    | none => exact fun _ h => nomatch h
    | some e => exact answer (e := (e.1,e.2,y.2.2)) z (V y rfl).2.1 (H.send _ _ _ _ e eq)

theorem prefixValid (m : M) (j : ℕ) (h : List (Bits k)) :
    Valid a R n b j ((earlierSteps P A n R choose active z m j).output h) := by
  induction j generalizing h with
  | zero => exact first H m
  | succ j ih =>
    rw [earlierSteps]
    exact previous H choose active z (ih _) _

theorem suffixValid {l : ℕ} (V : Valid a R n b l o) (j : ℕ) (h : List (Bits k)) :
    Valid a R n b (l+j) ((tail P A n R z o l j).output h) := by
  induction j generalizing h with
  | zero => exact V
  | succ j ih =>
    rw [V19ResponderProofSequence.tail]
    exact ordinary H z (ih _) _

variable (i : Fin (A.copies.count n))

theorem arrival (V : Valid a R n b (V19BranchExecution.answerAt A n i) o) (h : List (Bits k)) :
    Valid a R n b (offset A n i) ((arrive P A n R choose active z i o).output h) := by
  cases o with
  | none => exact fun _ h => nomatch h
  | some y =>
    simp only [arrive,V19ResponderProofLocal.map]
    cases eq : (emit P (V19BranchExecution.answerAt A n i) y).output h with
    | none => exact fun _ h => nomatch h
    | some e =>
      rw [arriving]
      split
      · exact answer (e := e) z (V y rfl).2.1 (emitted H _ _ _ eq)
      · exact fun _ h => nomatch h


end
end OwfCommit.V19ResponderProofSpace
