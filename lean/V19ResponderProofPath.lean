import V19ResponderProofCut
import V19TargetProofContinued
import V19TargetProofResume

/-! Read the selected cell, inject the supplied challenge, and append the typed answer. -/
namespace OwfCommit.V19ResponderProofPath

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
open V19PrivateStopping (Active componentActive wire)
open V19BranchExecution (answerAt)
open V19KeyInjection (Tape)
open V19ResponderProofRoute (reply earlier arriving)
open V19ScheduledRecorder (choose)
open V19RecordProofCodec (Table)
open V19PublicKey (Index)
open V19PadProofNormalize (Secure)
open V19FairTapeMachine (WidthCode)
open V19PooledInverterInstrument (Component)
open V19IndexedWireHash (Code)
set_option maxHeartbeats 1400000
attribute [local irreducible] V19Grid.schedule V19Abort.rule

open V19ResponderProofDispatch (codec lists)
open V19ResponderProofClock (Clock)
open V19ResponderProofSpace (Limits)
open V19ResponderProofPost (offset total later)
open V19ResponderProofRound (step mask arrive native)
open V19ResponderProofSequence (earlierSteps initial beginAt)
open V19ResponderProofLoop (Iterate)
open V19ResponderProofRange (frontRoom backRoom)
open V19PreKeyExecution (boundary)
open V19KeyInjection (inject Rest)
open V19ResponderProofController (Controller)
open V19ResponderProofClose (Output full ticks continued)
open V19ResponderProofPost (post postTime)
open V19ResponderProofMix (Feed)
open V19ResponderProofTrial (pairWidth)
open V19ResponderProofLaw (input)
open V19TargetProofTransport (Routine)
open V19KeyInjection (layout)
open V19TargetProofSchedule (Num)



structure Readout {X : Type} (r : X → ℕ) (u : X → Word)
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n last : X → ℕ) {p k : X → ℕ} {D : X → Circuit} (g : ∀ x, (D x).Control → Word)
    (out : ∀ x, Output I f (n x) (D x) (p x) (k x)) : Prop where
  call : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
    (z : ∀ y, Tape (V19Grid.schedule I.wire f) (n (a y))) (x : ∀ y, Bits (F.width (n (a y))))
    (entry : ∀ y, Option (Bits (F.width (n (a y)))))
    (t : Y → Transcript) (w : ∀ y, (D (a y)).Control), Access r u s v a →
    Computes s v (fun y => List.ofFn (z y)) → Computes s v (fun y => List.ofFn (x y)) →
    Computes s v (fun y => V19FlowProofSpec.record (entry y)) → History s v t →
    Computes s v (fun y => g (a y) (w y)) →
    Serves s v (fun y => out (a y) (z y) (x y) (entry y) (t y) (w y))
      (fun y => last (a y)) (fun _ => V19FlowProofSpec.record)

variable {X : Type} {r n slots p k j : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {D : X → Circuit} {g : ∀ x, (D x).Control → Word}
    {P : ∀ x, Driver (D x) (lists I f (n x) (slots x)) (p x) (k x)}
    (H : Controller r u I f n slots g P)
    {z : ∀ x, Tape (V19Grid.schedule I.wire f) (n x)}
    {c : ∀ x, Component I f (n x)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {m : ∀ x, lists I f (n x) (slots x)}
    {o : ∀ x, Option (Record (D x) (lists I f (n x) (slots x)))}
    {rest : ∀ x, Rest (V19Grid.schedule I.wire f) (n x) (i x)}

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
local notation "A" => fun x => codec I f (n x) (slots x) (D x) (g x)

variable {last w : X → ℕ} {out : ∀ x, Output I f (n x) (D x) (p x) (k x)}
    {v : ℕ → ℕ} {feed : Feed I v} {arg : ∀ x, Bits (v (n x))}
    {l : ∀ x, Fin (2^w x)} (hw : ∀ x, slots x = 2^w x)
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    (B : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (i x).val))
    (L : ∀ x, offset (V19Grid.schedule I.wire f) (n x) (i x) ≤
      total (V19Grid.schedule I.wire f) (n x) (V19Abort.rule I.wire f))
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
    (m : lists I f n s) (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (l : Fin (2^w)) :=
  m i (Fin.cast h.symm l)

include H hw hf C W B J L Z K V ok T

theorem selected {y : ∀ x, Saved (D x) (lists I f (n x) (slots x))}
    (Y : Computes r u (fun x => ((A) x).saved (y x))) :
    Serves r u (fun x => continued (P x) I f (n x) (w x) R (i x) (layout S (n x) (i x) (z x)).2
      (V19ScheduledRecorder.choose I f (n x)) (componentActive S (n x) (c x))
      (slotsAt I f (n x) (slots x) (w x) (hw x)) (fun _ => false)
      (out x) (fun y => I.wire.read (n x) (feed (n x) (arg x) y)) (l x) (y x))
      (fun x => postTime (P x) S (n x) R (i x)+last x) (fun _ => V19FlowProofSpec.record) := by

  have E := (V19ResponderProofCodec.saved (a := A) (z := y) H.fit Y).2
  let table := fun x => (y x).2.2.2
  have M := (V19ResponderProofCodec.unpack (a := A) (e := fun x => (y x).2) H.fit E).2.2
  obtain ⟨flag,payload,_,_,patched⟩ := V19TargetProofContinued.continued f C W
    (feed := feed) (arg := arg) (L := table) (i := i) (l := l) (tape := z)
    ok hw H.fit H.size H.slotsCode M J K V Z
  let entry := fun x => table x (i x) (Fin.cast (hw x).symm (l x))
  let x₀ := fun x => (entry x).getD (fun _ => false)
  let rest := fun x => (layout S (n x) (i x) (z x)).2
  let key := fun x =>
    V19KeyInjection.send I f (n x) (I.wire.read (n x) (feed (n x) (arg x) (x₀ x)))
  let tape := fun x => inject S (n x) (i x) (key x) (rest x)
  have stored : Computes r u (fun x => V19FlowProofSpec.record (entry x)) :=
    cat H.fit flag payload
  have resume := V19ResponderProofCut.resume (i := i) (rest := rest) (c := c)
    (key := key) (y := y) H hf C W B J L patched Y
  have block := H.clock.block H.fit
  have steps := plus H.fit block (times H.fit
    (V19TargetProofTimes.rest f C W (i := i) H.fit H.size J) H.clock.sendTime)
  have width := (V19HashProofEval.widths C H.fit H.size).2.1
  let Q := fun x (p : Record (D x) (lists I f (n x) (slots x))) =>
    out x (tape x) (x₀ x) (entry x) p.1 p.2.1
  refine V19TargetProofResume.continued Q (x := x₀) (m := last)
    (enc := fun x => ((A) x).state) H.clock.width steps width resume ?_ payload
  intro U s u' p t G Y
  obtain ⟨L,K,_⟩ := V19ResponderProofCodec.state (a := fun i => (A) (p i)) (y := t) G.fit Y
  exact T.call p (fun i => tape (p i)) (fun i => x₀ (p i)) (fun i => entry (p i)) _ _
    G (G.get patched) (G.get payload) (G.get stored) L K

theorem complete (M : Computes r u (fun x => V19RecordProofCodec.encode (m x))) :
    Serves r u (fun x => full (P x) I f (n x) (w x) R (i x) (layout S (n x) (i x) (z x)).2
      (V19ScheduledRecorder.choose I f (n x)) (componentActive S (n x) (c x))
      (slotsAt I f (n x) (slots x) (w x) (hw x)) (fun _ => false)
      (out x) (fun y => I.wire.read (n x) (feed (n x) (arg x) y)) (l x) (m x))
      (fun x => ticks (P x) I f (n x) R (i x) (last x))
      (fun _ => V19FlowProofSpec.record) := by
  obtain ⟨key,width,_⟩ := V19HashProofEval.widths C H.fit H.size
  have blank : Computes r u (fun x => List.ofFn (fun _ : Fin ((S).setup (n x)).keyWidth => false)) := by
    apply (uniformBits H.fit key false).output
    intro x
    simp only [List.ofFn_const,V19Grid.keyWidth]
  let rest := fun x => (layout S (n x) (i x) (z x)).2
  have U := V19TargetProofWires.inject f C W (i := i) (tape := z)
    (key := fun _ _ => false) H.fit H.size J blank Z
  have prepare := V19ResponderProofCut.prepare (i := i) (rest := rest) (m := m)
    (c := c) H hf C W B J L U M
  have count := times H.fit (plus H.fit (V19TargetProofTimes.before f C W (i := i)
    H.fit H.size J) (number H.fit 1)) (H.clock.block H.fit)
  let Q := fun x => continued (P x) I f (n x) (w x) R (i x) (rest x)
    (V19ScheduledRecorder.choose I f (n x)) (componentActive S (n x) (c x))
    (slotsAt I f (n x) (slots x) (w x) (hw x)) (fun _ => false)
    (out x) (fun y => I.wire.read (n x) (feed (n x) (arg x) y)) (l x)

  refine V19TargetProofResume.full Q (m := fun x => postTime (P x) S (n x) R (i x)+last x)
    (enc := fun x => ((A) x).saved) H.clock.width count (plus H.fit width width) prepare ?_
  intro Y s u' p y G E
  exact selected (c := fun j => c (p j)) (i := fun j => i (p j)) (l := fun j => l (p j))
    (z := fun j => z (p j)) (arg := fun j => arg (p j)) (feed := feed)
    (w := fun j => w (p j)) (y := y) (H.pull G) (fun j => hw (p j)) hf C W
    (G.get B) (G.get J) (fun j => L (p j)) (G.get Z) (G.get K) (G.get V) ok (T.pull G) E


end
end OwfCommit.V19ResponderProofPath

