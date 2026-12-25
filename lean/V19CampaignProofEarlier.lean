import V19CampaignProofDraw
import V19ResponderProofSequence

/-! The physical prefix used for earlier copies is also the selected-source prefix. The metadata formats differ, but their pullbacks coincide on every operator. -/
namespace OwfCommit.V19CampaignProofEarlier

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening V19PrivateStopping
open V19HeavyParentInstrument (Program)
open V19PropagateProof (pull pull_continueWith)
open V19ResponderProofEmbed (route pull_route pull_constant)
open V19CHVSourceInput (RowData fixed restore)
open V19UniformCollision (RowLabel Packet prefixCode emitBeforeCode emitCode restoreRow)
open TwoPhaseCommitment (Schedule)
open V19KeyInjection (Tape)
open private OwfCommit.V19UniformCollision.routeWith OwfCommit.V19UniformCollision.stepCode
  OwfCommit.V19UniformCollision.routeStep OwfCommit.V19UniformCollision.routeStep_law from V19UniformCollision
open private OwfCommit.V19CHVSourceInput.Sent OwfCommit.V19CHVSourceInput.sent
  OwfCommit.V19CHVSourceInput.emitBeforeProgram OwfCommit.V19CHVSourceInput.emitProgram
  OwfCommit.V19CHVSourceInput.postProgram OwfCommit.V19CHVSourceInput.reply
  OwfCommit.V19CHVSourceInput.restore_reply OwfCommit.V19CHVSourceInput.advance
  OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open scoped Classical
open PrefixExecution
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {C : Circuit} (D : Recording C)

def packet (e : Packet D) : OwfCommit.V19CHVSourceInput.Sent D := (e.digest,e.control,e.memory)
def row (z : RowLabel D) : RowData D := (z.transcript,z.control,z.memory)

theorem pull_map {A B : Type} (P : Program A C.memory) (f : A → B) (E : B → Operator C.memory) :
    pull (OwfCommit.V19CHVSourceInput.reportMap P f) E = pull P (E ∘ f) := rfl

theorem pull_gate {A B : Type} (P : Program A C.memory) (f : A → B) (E : B → Operator C.memory) :
    pull (OwfCommit.V19UniformCollision.routeWith (C := C) P f) E = pull P (E ∘ f) := by
  rw [OwfCommit.V19UniformCollision.routeWith,pull_continueWith]
  simp only [pull_constant,Function.comp_def]

theorem before (j : ℕ) (p : RowLabel D)
    (E : Option (OwfCommit.V19CHVSourceInput.Sent D) → Operator C.memory) :
    pull (OwfCommit.V19CHVSourceInput.emitBeforeProgram D j (row D p)) E =
      pull (emitBeforeCode D j p) (E ∘ Option.map (packet D)) := by
  rw [OwfCommit.V19CHVSourceInput.emitBeforeProgram,emitBeforeCode,pull_continueWith,pull_continueWith]
  apply congrArg (pull _)
  funext o
  rcases o with _ | ⟨m,u⟩
  · rw [pull_constant,pull_constant]; rfl
  · rw [pull_map,pull_gate]
    apply congrArg (pull _)
    funext z
    cases z <;> rfl

theorem emit (j : ℕ) (p : RowLabel D)
    (E : Option (OwfCommit.V19CHVSourceInput.Sent D) → Operator C.memory) :
    pull (OwfCommit.V19CHVSourceInput.emitProgram D j (row D p)) E =
      pull (emitCode D j p) (E ∘ Option.map (packet D)) := by
  unfold OwfCommit.V19CHVSourceInput.emitProgram emitCode
  cases D.postSend with
  | none => exact before D j p E
  | some op =>
    rw [pull_continueWith,pull_continueWith,before]
    apply congrArg (pull _)
    funext o
    rcases o with _ | ⟨m,c,mem⟩
    · rw [Function.comp_apply,Option.map_none,OwfCommit.V19CHVSourceInput.postProgram,
        pull_constant,pull_constant]
      rfl
    · simp only [Function.comp_apply,Option.map_some,packet,OwfCommit.V19CHVSourceInput.postProgram]
      rw [pull_map,pull_gate]
      apply congrArg (pull _)
      funext z
      cases z <;> rfl

variable (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (choose : Predicate D A n)
    (tape : Tape A n) (active : Active A n)

theorem reply (j : ℕ) (p : RowLabel D) (o : Option (Packet D)) :
    OwfCommit.V19CHVSourceInput.reply D A n R choose tape active j (row D p)
      (o.map (packet D)) =
    (OwfCommit.V19UniformCollision.routeStep D A n R choose active tape j p o).map (row D) := by
  have left := OwfCommit.V19CHVSourceInput.restore_reply D A n R choose tape active j
    (row D p) (o.map (packet D)) C.initial C.initial
  have right := OwfCommit.V19UniformCollision.routeStep_law D A n R choose active tape j p o
    C.initial C.initial
  have coal : OwfCommit.V19CHVSourceInput.sent D (o.map (packet D),C.initial) =
      o.map (V19UniformCollision.restorePacket D C.initial) := by cases o <;> rfl
  rw [coal] at left
  have e := left.trans right.symm
  let data := fun q : Row D => (q.transcript,q.control,q.memory)
  have he := congrArg (Option.map data) e
  have identityMap (a : Option (RowData D)) : a.map (fun x => x) = a := by cases a <;> rfl
  simp only [restore,Option.map_map,Function.comp_def,data,restoreRow,Prod.mk.eta,
    identityMap] at he
  exact he

theorem advance (j : ℕ) (p : Option (RowLabel D)) (E : Option (RowData D) → Operator C.memory) :
    pull (OwfCommit.V19CHVSourceInput.advance D A n R choose tape active j (p.map (row D))) E =
    pull (OwfCommit.V19UniformCollision.stepCode D A n R choose active tape j p)
      (E ∘ Option.map (row D)) := by
  cases p with
  | none =>
    rw [Option.map_none,OwfCommit.V19CHVSourceInput.advance,OwfCommit.V19UniformCollision.stepCode,
      pull_constant,pull_constant]
    rfl
  | some p =>
    rw [Option.map_some,OwfCommit.V19CHVSourceInput.advance,OwfCommit.V19UniformCollision.stepCode,
      pull_map,pull_gate,emit]
    apply congrArg (pull _)
    funext o
    simp only [Function.comp_apply,reply]

theorem earlier (j : ℕ) (E : Option (RowData D) → Operator C.memory) :
    pull (fixed D A n R choose tape active j) E =
      pull (prefixCode D A n R choose active tape j) (E ∘ Option.map (row D)) := by
  induction j generalizing E with
  | zero =>
    rw [fixed,prefixCode,pull_constant,pull_constant]
    rfl
  | succ j ih =>
    rw [fixed,prefixCode,pull_continueWith,pull_continueWith,ih]
    apply congrArg (pull _)
    funext p
    exact advance D A n R choose tape active j p E

end

end OwfCommit.V19CampaignProofEarlier
