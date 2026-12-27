import OwfCommit.Recording.ResponseSampler.Dispatch
import OwfCommit.Recording.ResponseSampler.Range
import OwfCommit.Recording.ResponseSampler.Step

/-! Uniform replay through the recorded prefix and the unrecorded tail. -/
namespace OwfCommit.ResponseSamplerController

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
open PrivateStopping (Active componentActive wire)
open BranchExecution (answerAt)
open KeyInjection (Tape)
open ResponseSamplerRoute (reply earlier arriving)
open PreKeyRecorder (choose)
open RecorderControllerCodec (Table)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open PooledInverterInstrument (Component)
open IndexedWireHash (Code)
set_option maxHeartbeats 1400000
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

open ResponseSamplerDispatch (codec lists)
open ResponseSamplerClock (Clock)
open ResponseSamplerSpace (Limits)
open ResponseSamplerPost (offset total later)
open ResponseSamplerRound (step mask arrive native)
open ResponseSamplerSequence (earlierSteps initial beginAt)
open ResponseSamplerLoop (Iterate)
open ResponseSamplerRange (frontRoom backRoom)
open PreKeyExecution (boundary)
open KeyInjection (inject Rest)


structure Controller {X : Type} (r : X → ℕ) (u : X → Word)
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n slots : X → ℕ) {p k : X → ℕ} {D : X → Circuit} (g : ∀ x, (D x).Control → Word)
    (P : ∀ x, Driver (D x) (lists I f (n x) (slots x)) (p x) (k x)) : Prop where
  fit : Fits r u
  size : Computes r u (digits n)
  slotsCode : Computes r u (digits slots)
  clock : Clock r u P (fun x => codec I f (n x) (slots x) (D x) (g x))
    (fun x => total (ProtocolGrid.schedule I.wire f) (n x) (ExchangeGrammar.rule I.wire f))
  start : Computes r u (fun x => g x (D x).control)
  limits : ∃ b : X → ℕ, Poly r b ∧ ∀ x,
    Limits (P x) (codec I f (n x) (slots x) (D x) (g x)) (ExchangeGrammar.rule I.wire f) (n x) (b x)

variable {X : Type} {r n slots p k j : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {D : X → Circuit} {g : ∀ x, (D x).Control → Word}
    {P : ∀ x, Driver (D x) (lists I f (n x) (slots x)) (p x) (k x)}
    (H : Controller r u I f n slots g P)
    {z : ∀ x, Tape (ProtocolGrid.schedule I.wire f) (n x)}
    {c : ∀ x, Component I f (n x)}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {m : ∀ x, lists I f (n x) (slots x)}
    {o : ∀ x, Option (Record (D x) (lists I f (n x) (slots x)))}
    {rest : ∀ x, Rest (ProtocolGrid.schedule I.wire f) (n x) (i x)}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "A" => fun x => codec I f (n x) (slots x) (D x) (g x)

include H

theorem Controller.pull {Y : Type} {s : Y → ℕ} {v : Y → Word} {a : Y → X} (B : Access r u s v a) :
    Controller s v I f (fun i => n (a i)) (fun i => slots (a i))
      (fun i => g (a i)) (fun i => P (a i)) where
  fit := B.fit
  size := B.get H.size
  slotsCode := B.get H.slotsCode
  clock := H.clock.pull B
  start := B.get H.start
  limits := by
    obtain ⟨l,L,F⟩ := H.limits
    exact ⟨fun i => l (a i),L.compose (a := a) B.scale,fun i => F (a i)⟩

theorem seed (M : Computes r u (fun x => RecorderControllerCodec.encode (m x))) :
    Computes r u (fun x => encode ((A) x).state (some (initial (D x) (m x)))) := by
  let y := fun x => initial (D x) (m x)
  have T := literal H.fit (record [])
  exact present (f := y) (e := fun x => ((A) x).state) H.fit
    (ResponseSamplerCodec.store (a := A) (y := y) H.fit T H.start M)

variable (hf : Secure f) (C : Code I) (W : WidthCode d)
    (Z : Computes r u (fun x => List.ofFn (z x)))
include hf C W Z

theorem prior (J : Computes r u (digits j))
    (L : ∀ x, j x ≤ total S (n x) R)
    (B : Computes r u (digits fun x => (c x).val))
    (M : Computes r u (fun x => RecorderControllerCodec.encode (m x))) :
    Serves r u (fun x => earlierSteps (P x) S (n x) R (PreKeyRecorder.choose I f (n x))
      (componentActive S (n x) (c x)) (z x) (m x) (j x))
      (fun x => j x*(P x).block) (fun x => encode ((A) x).state) := by
  simp only [ResponseSamplerRange.front]
  apply ResponseSamplerLoop.serves
  refine ⟨J,H.clock.width,H.clock.block H.fit,seed (m := m) H M,?_,?_⟩
  · obtain ⟨b,poly,F⟩ := H.limits
    refine ⟨_,ResponseSamplerSpace.poly poly (size H.fit J),?_⟩
    intro x l h lt _
    exact frontRoom (F x) _ h lt.le
  · intro Y s v a l q G small index E
    have enough := fun y => (small y).trans_le (L (a y))
    apply ResponseSamplerStep.recorded (o := q) (H.clock.pull G) G.fit enough index E
      (fun y => ((A) (a y)).state)
      (fun y => step (P (a y)) S (n (a y)) R (PreKeyRecorder.choose I f (n (a y)))
        (componentActive S (n (a y)) (c (a y))) (z (a y)) (l y))
      (fun y => earlier (C := D (a y)) S (n (a y)) R (PreKeyRecorder.choose I f (n (a y)))
        (componentActive S (n (a y)) (c (a y))) (z (a y)) (l y))
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    intro U w v' b t e K T V
    let M := G.trans K
    exact ResponseSamplerDispatch.earlierCode (D := fun i => D (a (b i)))
      (g := fun i => g (a (b i))) (e := e) (z := fun i => z (a (b i)))
      (c := fun i => c (a (b i))) hf C W K.fit (M.get H.size) T (M.get Z) V
      (M.get H.slotsCode) (M.get B) (K.get index)

theorem suffix (l : X → ℕ) (L : Computes r u (digits l)) (J : Computes r u (digits j))
    (len : ∀ x, l x+j x ≤ total S (n x) R)
    (O : Computes r u (fun x => encode ((A) x).state (o x))) :
    Serves r u (fun x => ResponseSamplerSequence.tail (P x) S (n x) R
      (z x) (o x) (l x) (j x)) (fun x => j x*(P x).sendTime)
      (fun x => encode ((A) x).state) := by
  simp only [ResponseSamplerRange.back]
  apply ResponseSamplerLoop.serves
  refine ⟨J,H.clock.width,H.clock.sendTime,O,?_,?_⟩
  · obtain ⟨b,poly,F⟩ := H.limits
    have len := fits_of_computes O H.fit
    refine ⟨_,len.add (ResponseSamplerSpace.poly poly (len.add (size H.fit J))),?_⟩
    intro x i h lt _
    exact backRoom (F x) _ h lt.le
  · intro Y s v a i q G small index E
    have enough (y) : l (a y) + i y < total S (n (a y)) R :=
      (Nat.add_lt_add_left (small y) _).trans_le (len (a y))
    have tick := plus G.fit (G.get L) index
    apply ResponseSamplerStep.plain (o := q) (H.clock.pull G) G.fit enough tick E
      (fun y => ResponseSamplerRoute.reply (C := D (a y)) S (n (a y)) R (z (a y)))
      (fun y => native (P (a y)) S (n (a y)) R (z (a y)) (l (a y)+i y))
      (fun _ => rfl) (fun _ _ => rfl)
    intro U w v' b t e K T V
    let M := G.trans K
    exact ResponseSamplerDispatch.plain (D := fun y => D (a (b y)))
      (g := fun y => g (a (b y))) (e := e) (z := fun y => z (a (b y))) hf C W
      K.fit (M.get H.size) T (M.get Z) V


end
end OwfCommit.ResponseSamplerController
