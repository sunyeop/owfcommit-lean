import V19ResponderProofEmit
import V19ResponderProofRound

/-! Uniform round composition for recorded and plain sends. -/
namespace OwfCommit.V19ResponderProofStep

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
open V19ResponderProofClock (Clock)
open V19ResponderProofChain (chain branchMap)
open V19ResponderProofRound (step mask arrive native)
open V19ResponderProofRoute (reply earlier arriving Select)
open V19PrivateStopping (Active wire)
open V19BranchExecution (answerAt)
open V19KeyInjection (Tape)
open TwoPhaseCommitment (Schedule)
open V19ResponderProofOption (replace)

variable {X : Type} {r n d k j : X → ℕ} {u : X → Word}
    {C : X → Circuit} {M : X → Type} {a : ∀ x, Codec (C x) (M x)}
    {P : ∀ x, Driver (C x) (M x) (d x) (k x)}
    {o : ∀ x, Option (Record (C x) (M x))}
    (A : Clock r u P a n) (fit : Fits r u) (lt : ∀ x, j x < n x)
    (J : Computes r u (digits j)) (O : Computes r u (fun x => encode (a x).state (o x)))


include A fit lt J O
theorem recorded {β : X → Type} (b : ∀ x, β x → Word)
    (G : ∀ x, Option (Record (C x) (M x)) → Plan (Option (β x)) (d x) (k x))
    (f : ∀ x, Transcript → Option (Emitted (C x) (M x)) → Option (β x))
    (fail : ∀ x, G x none = constant none)
    (go : ∀ x y, G x (some y) = V19ResponderProofLocal.map (emit (P x) (j x) y) (f x y.1))
    (empty : ∀ x t, f x t none = none)
    (next : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (t : Y → Transcript) (e : ∀ y, Emitted (C (p y)) (M (p y))),
      Access r u s v p → History s v t → Computes s v (fun i => (a (p i)).out (e i)) →
      Computes s v (fun i => encode (b (p i)) (f (p i) (t i) (some (e i))))) :
    Serves r u (fun x => G x (o x)) (fun x => (P x).block) (fun x => encode (b x)) := by
  apply V19ResponderProofOption.serves (e := fun x => (a x).state) (o := o) fit O
  · intro Y s v p y H eq D
    have emit := V19ResponderProofEmit.all (y := y) (A.pull H) H.fit
      (fun i => lt (p i)) (H.get J) D
    have T := (V19ResponderProofCodec.state (a := fun i => a (p i)) (y := y) H.fit D).1

    simp only [eq,go]
    apply branchMap (fun i => f (p i) (y i).1) emit
    · apply (literal H.fit [false]).output
      intro i
      simp only [empty,encode]
    intro Z q w g e B E
    exact next _ _ e (H.trans B) (B.get T) E
  · intro Y s v p H eq
    simp only [eq,fail]
    exact failed H.fit

theorem save :
    Serves r u (fun x => mask (P x) (j x) (o x))
      (fun x => (P x).block) (fun x => encode (a x).saved) := by
  apply recorded (o := o) A fit lt J O (fun x => (a x).saved)
    (fun x => mask (P x) (j x)) (fun _ t => Option.map (fun e => (t,e)))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  intro Y s v p t e H T E
  exact present (e := fun i => (a (p i)).saved) (f := fun i => (t i,e i)) H.fit
    (cat H.fit (wrap H.fit T) E)

theorem plain (f : ∀ x, Transcript → Emitted (C x) (M x) → Option (Record (C x) (M x)))
    (G : ∀ x, Option (Record (C x) (M x)) → Plan (Option (Record (C x) (M x))) (d x) (k x))
    (fail : ∀ x, G x none = constant none)
    (go : ∀ x y, G x (some y) = V19ResponderProofLocal.map ((P x).send (j x) y.1 y.2.1)
      (fun o => o.bind (fun z => f x y.1 (z.1,z.2,y.2.2))))
    (next : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (t : Y → Transcript) (e : ∀ y, Emitted (C (p y)) (M (p y))),
      Access r u s v p → History s v t → Computes s v (fun i => (a (p i)).out (e i)) →
      Computes s v (fun i => encode (a (p i)).state (f (p i) (t i) (e i)))) :
    Serves r u (fun x => G x (o x)) (fun x => (P x).sendTime)
      (fun x => encode (a x).state) := by

  apply V19ResponderProofOption.serves (e := fun x => (a x).state) (o := o) fit O
  · intro Y s v p y H eq D
    obtain ⟨T,B,L⟩ := V19ResponderProofCodec.state (a := fun i => a (p i)) (y := y) H.fit D
    have send := A.send p _ _ _ H (fun i => lt (p i)) (H.get J) T B
    simp only [eq,go]
    apply branchMap _ send (literal H.fit [false])
    intro Z q w g e G E
    have pair := V19ResponderProofCodec.sent (a := fun i => a (p (g i))) (p := e) G.fit E
    let packet := fun i => ((e i).1,(e i).2,(y (g i)).2.2)
    have enc := V19ResponderProofCodec.pack (a := fun i => a (p (g i))) (e := packet)
      G.fit pair.1 pair.2 (G.get L)
    exact next _ _ packet (H.trans G) (G.get T) enc
  · intro Y s v p H eq
    simp only [eq,fail]
    exact failed H.fit


end
end OwfCommit.V19ResponderProofStep

