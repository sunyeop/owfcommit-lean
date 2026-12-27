import OwfCommit.Arguments.OpeningDevices.DomainIndex
import OwfCommit.Extraction.QuerySuffix.Pack

/-! Recover the controller input from a component, repetition, target, pick and public tape. -/
namespace OwfCommit.OpeningDeviceDomainPack

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open TargetReductionEnvelope (extend)
open RecorderControllerBudget (Budget)
open OpeningDevice (cover cover_budget)
open QuerySuffixPack (Query)
open ChoiceCircuitCodec (save)
open HonestSuffixTape (pack)
open OpeningDeviceDomainIndex (Index)
open NativeIHSource (Choice)
open InteractiveHashing (PublicTranscript)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r c j m w t s p : X → ℕ} {u : X → Word}

abbrev Base (c j m w : X → ℕ) := Index c j (fun x => w x + m x)

abbrev Input (c j m w t s p : X → ℕ) :=
  Query (fun a : Base c j m w => t a.x) (fun a => s a.x) (fun a => p a.x)
    (fun a => m a.x) (fun a => w a.x)

abbrev root (z : Input c j m w t s p) := z.x.x

abbrev scale (r : X → ℕ) (z : Input c j m w t s p) := r z.x.x

def query (x : X) (a : Fin (c x)) (b : Fin (j x)) (y : Bits (w x + m x))
    (z : Choice (t x) (s x) (p x)) (τ : PublicTranscript (m x) (w x)) :
    Input c j m w t s p :=
  ⟨⟨x,a,b,y⟩,z,τ⟩

structure Packed (r : X → ℕ) (u : X → Word) (v : Input c j m w t s p → Word) : Prop where
  base : Access r u (scale r) v root
  component : Num (scale r) v (fun y => y.x.component.val)
  repetition : Num (scale r) v (fun y => y.x.repetition.val)
  target : Computes (scale r) v (fun y => List.ofFn y.x.target)
  pick : Computes (scale r) v (fun y => save y.pick)
  tape : Computes (scale r) v (fun y => pack y.tape)
  access : ∀ {Y : Type} {d : Y → ℕ} {a : Y → Word} (f : Y → Input c j m w t s p),
    Access r u d a (fun i => (f i).x.x) →
    Num d a (fun i => (f i).x.component.val) →
    Num d a (fun i => (f i).x.repetition.val) →
    Computes d a (fun i => List.ofFn (f i).x.target) →
    Computes d a (fun i => save (f i).pick) →
    Computes d a (fun i => pack (f i).tape) →
    Access (scale r) v d a f

theorem bundle (H : Fits r u) (R : Num r u r) (C : Num r u c) (J : Num r u j)
    (M : Num r u m) (W : Num r u w) (T : Num r u t) (P : Num r u p) :
    ∃ v : Input c j m w t s p → Word, Packed r u v := by
  obtain ⟨_,A⟩ := OpeningDeviceDomainIndex.pack H R C J (plus H W M)
  obtain ⟨v,B⟩ := Query.pack (sites := fun a : Base c j m w => s a.x) A.base.fit
    (A.base.get R) (A.base.get T) (A.base.get P) (A.base.get M) (A.base.get W)
  refine ⟨v,A.base.trans B.base,B.base.get A.component,B.base.get A.repetition,
    B.base.get A.target,B.pick,B.tape,?_⟩
  intro Y d a f U L K E F G
  exact B.access f (A.access (fun i => (f i).x) U L K E) F G

end
end OwfCommit.OpeningDeviceDomainPack
