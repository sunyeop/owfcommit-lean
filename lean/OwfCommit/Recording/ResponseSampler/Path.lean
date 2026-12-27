import OwfCommit.Recording.ResponseSampler.Cut
import OwfCommit.Hashing.TargetReduction.Continued
import OwfCommit.Hashing.TargetReduction.Resume

/-! Read the selected cell, inject the supplied challenge, and append the typed answer. -/
namespace OwfCommit.ResponseSamplerPath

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
open ResponseSamplerController (Controller)
open ResponseSamplerClose (Output full ticks continued)
open ResponseSamplerPost (post postTime)
open ResponseSamplerMix (Feed)
open ResponseSamplerTrial (pairWidth)
open ResponseSamplerLaw (input)
open TargetReductionTransport (Routine)
open KeyInjection (layout)
open TargetReductionSchedule (Num)



structure Readout {X : Type} (r : X → ℕ) (u : X → Word)
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n last : X → ℕ) {p k : X → ℕ} {D : X → Circuit} (g : ∀ x, (D x).Control → Word)
    (out : ∀ x, Output I f (n x) (D x) (p x) (k x)) : Prop where
  call : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
    (z : ∀ y, Tape (ProtocolGrid.schedule I.wire f) (n (a y))) (x : ∀ y, Bits (F.width (n (a y))))
    (entry : ∀ y, Option (Bits (F.width (n (a y)))))
    (t : Y → Transcript) (w : ∀ y, (D (a y)).Control), Access r u s v a →
    Computes s v (fun y => List.ofFn (z y)) → Computes s v (fun y => List.ofFn (x y)) →
    Computes s v (fun y => MeasuredProgramSpec.record (entry y)) → History s v t →
    Computes s v (fun y => g (a y) (w y)) →
    Serves s v (fun y => out (a y) (z y) (x y) (entry y) (t y) (w y))
      (fun y => last (a y)) (fun _ => MeasuredProgramSpec.record)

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

variable {last w : X → ℕ} {out : ∀ x, Output I f (n x) (D x) (p x) (k x)}
    {v : ℕ → ℕ} {feed : Feed I v} {arg : ∀ x, Bits (v (n x))}
    {l : ∀ x, Fin (2^w x)} (hw : ∀ x, slots x = 2^w x)
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    (B : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (i x).val))
    (L : ∀ x, offset (ProtocolGrid.schedule I.wire f) (n x) (i x) ≤
      total (ProtocolGrid.schedule I.wire f) (n x) (ExchangeGrammar.rule I.wire f))
    (Z : Computes r u (fun x => List.ofFn (z x)))
    (K : Num r u (fun x => (l x).val))
    (V : Computes r u (fun x => List.ofFn (arg x)))
    (ok : Routine (a := v) (b := F.width) (v := input I) feed)
    (T : Readout r u I f n last g out)

theorem Readout.pull {Y : Type} {s : Y → ℕ} {w : Y → Word} {a : Y → X}
    (B : Access r u s w a) (T : Readout r u I f n last g out) :
    Readout s w I f (fun y => n (a y)) (fun y => last (a y))
      (fun y => g (a y)) (fun y => out (a y)) where
  call _ z x e t c G := T.call _ z x e t c (B.trans G)

abbrev slotsAt (I : Index F) (f : FunctionFamily d) (n s w : ℕ) (h : s = 2^w)
    (m : lists I f n s) (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (l : Fin (2^w)) :=
  m i (Fin.cast h.symm l)

include H hw hf C W B J L Z K V ok T

theorem selected {y : ∀ x, Saved (D x) (lists I f (n x) (slots x))}
    (Y : Computes r u (fun x => ((A) x).saved (y x))) :
    Serves r u (fun x => continued (P x) I f (n x) (w x) R (i x) (layout S (n x) (i x) (z x)).2
      (PreKeyRecorder.choose I f (n x)) (componentActive S (n x) (c x))
      (slotsAt I f (n x) (slots x) (w x) (hw x)) (fun _ => false)
      (out x) (fun y => I.wire.read (n x) (feed (n x) (arg x) y)) (l x) (y x))
      (fun x => postTime (P x) S (n x) R (i x)+last x) (fun _ => MeasuredProgramSpec.record) := by

  have E := (ResponseSamplerCodec.saved (a := A) (z := y) H.fit Y).2
  let table := fun x => (y x).2.2.2
  have M := (ResponseSamplerCodec.unpack (a := A) (e := fun x => (y x).2) H.fit E).2.2
  obtain ⟨flag,payload,_,_,patched⟩ := TargetReductionContinued.continued f C W
    (feed := feed) (arg := arg) (L := table) (i := i) (l := l) (tape := z)
    ok hw H.fit H.size H.slotsCode M J K V Z
  let entry := fun x => table x (i x) (Fin.cast (hw x).symm (l x))
  let x₀ := fun x => (entry x).getD (fun _ => false)
  let rest := fun x => (layout S (n x) (i x) (z x)).2
  let key := fun x =>
    KeyInjection.send I f (n x) (I.wire.read (n x) (feed (n x) (arg x) (x₀ x)))
  let tape := fun x => inject S (n x) (i x) (key x) (rest x)
  have stored : Computes r u (fun x => MeasuredProgramSpec.record (entry x)) :=
    cat H.fit flag payload
  have resume := ResponseSamplerCut.resume (i := i) (rest := rest) (c := c)
    (key := key) (y := y) H hf C W B J L patched Y
  have block := H.clock.block H.fit
  have steps := plus H.fit block (times H.fit
    (TargetReductionTimes.rest f C W (i := i) H.fit H.size J) H.clock.sendTime)
  have width := (IndexedHashCircuitEval.widths C H.fit H.size).2.1
  let Q := fun x (p : Record (D x) (lists I f (n x) (slots x))) =>
    out x (tape x) (x₀ x) (entry x) p.1 p.2.1
  refine TargetReductionResume.continued Q (x := x₀) (m := last)
    (enc := fun x => ((A) x).state) H.clock.width steps width resume ?_ payload
  intro U s u' p t G Y
  obtain ⟨L,K,_⟩ := ResponseSamplerCodec.state (a := fun i => (A) (p i)) (y := t) G.fit Y
  exact T.call p (fun i => tape (p i)) (fun i => x₀ (p i)) (fun i => entry (p i)) _ _
    G (G.get patched) (G.get payload) (G.get stored) L K

theorem complete (M : Computes r u (fun x => RecorderControllerCodec.encode (m x))) :
    Serves r u (fun x => full (P x) I f (n x) (w x) R (i x) (layout S (n x) (i x) (z x)).2
      (PreKeyRecorder.choose I f (n x)) (componentActive S (n x) (c x))
      (slotsAt I f (n x) (slots x) (w x) (hw x)) (fun _ => false)
      (out x) (fun y => I.wire.read (n x) (feed (n x) (arg x) y)) (l x) (m x))
      (fun x => ticks (P x) I f (n x) R (i x) (last x))
      (fun _ => MeasuredProgramSpec.record) := by
  obtain ⟨key,width,_⟩ := IndexedHashCircuitEval.widths C H.fit H.size
  have blank : Computes r u (fun x => List.ofFn (fun _ : Fin ((S).setup (n x)).keyWidth => false)) := by
    apply (uniformBits H.fit key false).output
    intro x
    simp only [List.ofFn_const,ProtocolGrid.keyWidth]
  let rest := fun x => (layout S (n x) (i x) (z x)).2
  have U := TargetReductionWires.inject f C W (i := i) (tape := z)
    (key := fun _ _ => false) H.fit H.size J blank Z
  have prepare := ResponseSamplerCut.prepare (i := i) (rest := rest) (m := m)
    (c := c) H hf C W B J L U M
  have count := times H.fit (plus H.fit (TargetReductionTimes.before f C W (i := i)
    H.fit H.size J) (number H.fit 1)) (H.clock.block H.fit)
  let Q := fun x => continued (P x) I f (n x) (w x) R (i x) (rest x)
    (PreKeyRecorder.choose I f (n x)) (componentActive S (n x) (c x))
    (slotsAt I f (n x) (slots x) (w x) (hw x)) (fun _ => false)
    (out x) (fun y => I.wire.read (n x) (feed (n x) (arg x) y)) (l x)

  refine TargetReductionResume.full Q (m := fun x => postTime (P x) S (n x) R (i x)+last x)
    (enc := fun x => ((A) x).saved) H.clock.width count (plus H.fit width width) prepare ?_
  intro Y s u' p y G E
  exact selected (c := fun j => c (p j)) (i := fun j => i (p j)) (l := fun j => l (p j))
    (z := fun j => z (p j)) (arg := fun j => arg (p j)) (feed := feed)
    (w := fun j => w (p j)) (y := y) (H.pull G) (fun j => hw (p j)) hf C W
    (G.get B) (G.get J) (fun j => L (p j)) (G.get Z) (G.get K) (G.get V) ok (T.pull G) E


end
end OwfCommit.ResponseSamplerPath
