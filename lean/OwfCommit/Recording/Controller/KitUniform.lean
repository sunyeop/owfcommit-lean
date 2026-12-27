import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.Recording.Controller.Kit
import OwfCommit.Recording.TrialSubspace.Programs
import OwfCommit.Recording.TrialSubspace.Codec

/-! The address interval for the coarse label and the verdict wire
are shared between the unitary words and their classical interface. -/
namespace OwfCommit.RecorderControllerKit

open ClassicalInteraction RepairOperation TrialSubspace
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open VerifierInputList (Commands)
open GateStream (rawStep)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p j g n k f : X → ℕ} {u : X → Word}
  {T : ∀ x, Kit (p x) (j x) (g x) (n x) (k x)}
  {Z : X → Type} {code : ∀ x, Z x ↪ Bits (n x)} {decode : ∀ x, Bits (n x) → Z x}

structure Uniform (r : X → ℕ) (u : X → Word)
    (T : ∀ x, Kit (p x) (j x) (g x) (n x) (k x)) : Prop where
  sender : Num r u p
  trial : Num r u j
  estimate : Num r u g
  width : Num r u k
  length : Num r u n
  layout : ∃ base, Num r u base ∧ (∀ x, base x + n x ≤ j x) ∧
    ∀ x b, ((T x).r b).val = base x + b.val
  flag : Num r u (fun x => (T x).a.val)
  first : Commands r u (fun x => (T x).W.map rawStep)
  second : Commands r u (fun x => (T x).A.map rawStep)

theorem Uniform.programs (U : Uniform r u T) (H : Fits r u)
    (D : Emit.Decoder r u decode (fun x z => List.ofFn (code x z))) :
    Programs r u (fun x => (T x).components (code x) (decode x))
      (fun x z => List.ofFn (code x z)) := by
  obtain ⟨base,B,L,adr⟩ := U.layout
  exact Emit.programs (wire := fun x => (T x).r) (a := fun x => (T x).a)
    (W := fun x => (T x).W) (A := fun x => (T x).A)
    (code := code) (decode := decode)
    (fun x => (T x).timeJ) (fun x => (T x).timeE)
    (fun x => (T x).freeJ) (fun x => (T x).freeE) (fun x => (T x).time)
    H U.sender U.trial U.estimate U.width U.length B L adr U.flag U.first U.second D

theorem Uniform.source (U : Uniform r u T) (H : Fits r u) (F : Num r u f)
    (D : Emit.Decoder r u decode (fun x z => List.ofFn (code x z))) :
    Serves r u (fun x => (TrialSubspace.source ((T x).components (code x) (decode x)) (f x)).plan)
      (fun x => duration (f x)) (fun _ a => [a]) :=
  source_serves H U.width F (U.programs H (code := code) D)

theorem Uniform.recorded (U : Uniform r u T) (H : Fits r u) (F : Num r u f)
    (D : Emit.Decoder r u decode (fun x z => List.ofFn (code x z))) :
    Serves r u (fun x => (TrialSubspace.recorded ((T x).components (code x) (decode x)) (f x)).plan)
      (fun x => duration (f x)) (fun x z => List.ofFn (code x z)) :=
  recorded_serves H U.width F (U.programs H (code := code) D)

end
end OwfCommit.RecorderControllerKit
