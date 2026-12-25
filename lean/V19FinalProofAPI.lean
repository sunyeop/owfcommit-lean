import V19FinalProofDispatch
import V19FinalProofCover
import V19RecordProofConcrete
import V19FinishProofWire

/-! Inputs and output guarantees for the checked terminal. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19PublicKey V19RecordProofConcrete
open V19FlowProofPlan (Plan Bounded)
open V19FlowProofSpec (record)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19SlotProofValid (start)
open V19ResponderProofLink (Final)
open V19ResponderProofData (Access Serves)
open V19RecordProofBudget (Budget)
open V19TailProofCode (Point point)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19ProtectedMiss (sitesAt)
open V19UniformSender (width)
open V19OperationalPooledCHV NativeIHSource InteractiveHashing
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofHistory (History)
open V19PickProofCodec (save)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19FiniteGateCompiler.precision
  V19PublicModelSchedule.trials V19MotionProof.ipull

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (A : V19UniformSender.Program) (sign : Bool) (a : ℕ)
local notation "S" => V19Grid.schedule I.wire f
local notation "P" => V19PublicTheorem.protocol I.wire f

abbrev setup (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) :=
  parameters I f n h sign a P A

structure Task (n b : ℕ) where
  normal : (V19Grid.schedule I.wire f).normal n = true
  c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1)
  j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1)
  pick : Choice (installed (setup I f A sign a n normal) b).T (sitesAt I f n)
    (installed (setup I f A sign a n normal) b).padded
  tape : PublicTranscript (pivots n (d n)) (output n 0)
  target : Bits (output n 0 + pivots n (d n))

variable {I f A sign a}

namespace Task
variable {n b : ℕ} (z : Task I f A sign a n b)

abbrev G := setup I f A sign a n z.normal
abbrev copy := V19MarkedDecomposition.componentCopies S n z.c z.j
abbrev rounds := (installed z.G b).T
abbrev fuel := z.G.precision b
abbrev pairs := V19UniformEstimateCutoff.pairs z.fuel
abbrev time := ticks z.rounds (12*(z.pairs+1)+7) z.fuel

end Task

variable {X : Type} {r n b : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))

abbrev Plans (A : V19UniformSender.Program) (n l g k : X → ℕ) :=
  ∀ x, Point → Plan (Option (Bits (n x))) (2^widthAll (width A (n x)) (l x) (g x)) (k x)

structure Valid (r : X → ℕ) (u : X → Word) (L l g k : X → ℕ) (E : Plans A n l g k) : Prop where
  bounded : ∀ x q, Bounded (E x q) (D x).time
  final : ∀ x q, (point q).length ≤ L x →
    ∀ step, step < (P).rounds (n x) →
    Final (rel (D x).G (b x) (slice (start (p := width A (n x)) rfl (l x) (g x))) step)
      (E x q) (D x).time
      (V19FinishProof.endpoint (D x).G (b x) (D x).c (D x).j (PMF.pure (0 : Fin 1)) 0
        (D x).pick (D x).tape q (D x).target)
  serves : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (q : Y → Point),
    Access r u s v a → Computes s v (fun y => point (q y)) →
    (∀ y, (point (q y)).length ≤ L (a y)) →
    Serves s v (fun y => E (a y) (q y)) (fun y => (D (a y)).time) (fun _ => record)

def Prepared (r : X → ℕ) (u : X → Word) (L : X → ℕ) :=
  ∃ W : X → ℕ → ℕ → ℕ → Prop, Budget r u W ∧
    ∀ {l g k}, Num r u l → Num r u g → Num r u k →
      (∀ x, W x (l x) (g x) (k x)) →
      ∃ E : Plans A n l g k, Valid D r u L l g k E

structure Public (r : X → ℕ) (u : X → Word) (L : X → ℕ) : Prop where
  fit : Fits r u
  scale : Num r u r
  size : Num r u n
  width : Num r u b
  bound : Num r u L
  component : Num r u (fun x => (D x).c.val)
  copy : Num r u (fun x => (D x).copy.val)
  site : Num r u (fun x => (D x).pick.site.val)
  pick : Computes r u (fun x => save (D x).pick)
  tape : History r u (fun x => encodeFrom 0 (D x).tape)
  target : Computes r u (fun x => List.ofFn (D x).target)

end
end OwfCommit.V19FinalProof
