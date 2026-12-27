import OwfCommit.Recording.Construction.Draw
import OwfCommit.Recording.ResponseSampler.Sequence

/-! The physical prefix used for earlier copies is also the selected-source prefix. The metadata formats differ, but their pullbacks coincide on every operator. -/
namespace OwfCommit.RecorderConstructionEarlier

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening PrivateStopping
open HeavyParentInstrument (Program)
open EffectBound (pull pull_continueWith)
open ResponseSamplerEmbed (route pull_route pull_constant)
open CHVSourceInput (RowData fixed restore)
open UniformCollision (RowLabel Packet prefixCode emitBeforeCode emitCode restoreRow)
open TwoPhaseCommitment (Schedule)
open KeyInjection (Tape)
open private OwfCommit.UniformCollision.routeWith OwfCommit.UniformCollision.stepCode
  OwfCommit.UniformCollision.routeStep OwfCommit.UniformCollision.routeStep_law from OwfCommit.Binding.Reduction.UniformCollision
open private OwfCommit.CHVSourceInput.Sent OwfCommit.CHVSourceInput.sent
  OwfCommit.CHVSourceInput.emitBeforeProgram OwfCommit.CHVSourceInput.emitProgram
  OwfCommit.CHVSourceInput.postProgram OwfCommit.CHVSourceInput.reply
  OwfCommit.CHVSourceInput.restore_reply OwfCommit.CHVSourceInput.advance
  OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open scoped Classical
open PrefixExecution
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {C : Circuit} (D : Recording C)

def packet (e : Packet D) : OwfCommit.CHVSourceInput.Sent D := (e.digest,e.control,e.memory)
def row (z : RowLabel D) : RowData D := (z.transcript,z.control,z.memory)

theorem pull_map {A B : Type} (P : Program A C.memory) (f : A → B) (E : B → Operator C.memory) :
    pull (OwfCommit.CHVSourceInput.reportMap P f) E = pull P (E ∘ f) := rfl

theorem pull_gate {A B : Type} (P : Program A C.memory) (f : A → B) (E : B → Operator C.memory) :
    pull (OwfCommit.UniformCollision.routeWith (C := C) P f) E = pull P (E ∘ f) := by
  rw [OwfCommit.UniformCollision.routeWith,pull_continueWith]
  simp only [pull_constant,Function.comp_def]

theorem before (j : ℕ) (p : RowLabel D)
    (E : Option (OwfCommit.CHVSourceInput.Sent D) → Operator C.memory) :
    pull (OwfCommit.CHVSourceInput.emitBeforeProgram D j (row D p)) E =
      pull (emitBeforeCode D j p) (E ∘ Option.map (packet D)) := by
  rw [OwfCommit.CHVSourceInput.emitBeforeProgram,emitBeforeCode,pull_continueWith,pull_continueWith]
  apply congrArg (pull _)
  funext o
  rcases o with _ | ⟨m,u⟩
  · rw [pull_constant,pull_constant]; rfl
  · rw [pull_map,pull_gate]
    apply congrArg (pull _)
    funext z
    cases z <;> rfl

theorem emit (j : ℕ) (p : RowLabel D)
    (E : Option (OwfCommit.CHVSourceInput.Sent D) → Operator C.memory) :
    pull (OwfCommit.CHVSourceInput.emitProgram D j (row D p)) E =
      pull (emitCode D j p) (E ∘ Option.map (packet D)) := by
  unfold OwfCommit.CHVSourceInput.emitProgram emitCode
  cases D.postSend with
  | none => exact before D j p E
  | some op =>
    rw [pull_continueWith,pull_continueWith,before]
    apply congrArg (pull _)
    funext o
    rcases o with _ | ⟨m,c,mem⟩
    · rw [Function.comp_apply,Option.map_none,OwfCommit.CHVSourceInput.postProgram,
        pull_constant,pull_constant]
      rfl
    · simp only [Function.comp_apply,Option.map_some,packet,OwfCommit.CHVSourceInput.postProgram]
      rw [pull_map,pull_gate]
      apply congrArg (pull _)
      funext z
      cases z <;> rfl

variable (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (choose : Predicate D A n)
    (tape : Tape A n) (active : Active A n)

theorem reply (j : ℕ) (p : RowLabel D) (o : Option (Packet D)) :
    OwfCommit.CHVSourceInput.reply D A n R choose tape active j (row D p)
      (o.map (packet D)) =
    (OwfCommit.UniformCollision.routeStep D A n R choose active tape j p o).map (row D) := by
  have left := OwfCommit.CHVSourceInput.restore_reply D A n R choose tape active j
    (row D p) (o.map (packet D)) C.initial C.initial
  have right := OwfCommit.UniformCollision.routeStep_law D A n R choose active tape j p o
    C.initial C.initial
  have coal : OwfCommit.CHVSourceInput.sent D (o.map (packet D),C.initial) =
      o.map (UniformCollision.restorePacket D C.initial) := by cases o <;> rfl
  rw [coal] at left
  have e := left.trans right.symm
  let data := fun q : Row D => (q.transcript,q.control,q.memory)
  have he := congrArg (Option.map data) e
  have identityMap (a : Option (RowData D)) : a.map (fun x => x) = a := by cases a <;> rfl
  simp only [restore,Option.map_map,Function.comp_def,data,restoreRow,Prod.mk.eta,
    identityMap] at he
  exact he

theorem advance (j : ℕ) (p : Option (RowLabel D)) (E : Option (RowData D) → Operator C.memory) :
    pull (OwfCommit.CHVSourceInput.advance D A n R choose tape active j (p.map (row D))) E =
    pull (OwfCommit.UniformCollision.stepCode D A n R choose active tape j p)
      (E ∘ Option.map (row D)) := by
  cases p with
  | none =>
    rw [Option.map_none,OwfCommit.CHVSourceInput.advance,OwfCommit.UniformCollision.stepCode,
      pull_constant,pull_constant]
    rfl
  | some p =>
    rw [Option.map_some,OwfCommit.CHVSourceInput.advance,OwfCommit.UniformCollision.stepCode,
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

end OwfCommit.RecorderConstructionEarlier
