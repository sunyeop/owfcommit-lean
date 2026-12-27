import OwfCommit.Arguments.OpeningDevices.Dispatch
import OwfCommit.Arguments.OpeningDevices.Cover
import OwfCommit.Recording.Controller.Concrete
import OwfCommit.Extraction.CandidateCheck.Wire

/-! Inputs and output guarantees for the checked terminal. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction PublicHashKey RecorderControllerConcrete
open MeasuredProgramPlan (Plan Bounded)
open MeasuredProgramSpec (record)
open RecorderControllerSetup (installed rel)
open RecorderControllerNative (slice)
open TrialWireValid (start)
open ResponseSamplerLink (Final)
open ResponseSamplerData (Access Serves)
open RecorderControllerBudget (Budget)
open HonestSuffixCode (Point point)
open ThresholdParameters (output)
open TreeSourceExtraction (pivots)
open ProtectedMiss (sitesAt)
open SenderMachine (width)
open OperationalPooledCHV NativeIHSource InteractiveHashing
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmHistory (History)
open ChoiceCircuitCodec (save)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  PublicModelSchedule.trials RepairOperation.ipull

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (A : SenderMachine.Program) (sign : Bool) (a : ℕ)
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "P" => PublicTheorem.protocol I.wire f

abbrev setup (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) :=
  parameters I f n h sign a P A

structure Task (n b : ℕ) where
  normal : (ProtocolGrid.schedule I.wire f).normal n = true
  c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1)
  j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1)
  pick : Choice (installed (setup I f A sign a n normal) b).T (sitesAt I f n)
    (installed (setup I f A sign a n normal) b).padded
  tape : PublicTranscript (pivots n (d n)) (output n 0)
  target : Bits (output n 0 + pivots n (d n))

variable {I f A sign a}

namespace Task
variable {n b : ℕ} (z : Task I f A sign a n b)

abbrev G := setup I f A sign a n z.normal
abbrev copy := MarkedDecomposition.componentCopies S n z.c z.j
abbrev rounds := (installed z.G b).T
abbrev fuel := z.G.precision b
abbrev pairs := UniformEstimateCutoff.pairs z.fuel
abbrev time := ticks z.rounds (12*(z.pairs+1)+7) z.fuel

end Task

variable {X : Type} {r n b : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))

abbrev Plans (A : SenderMachine.Program) (n l g k : X → ℕ) :=
  ∀ x, Point → Plan (Option (Bits (n x))) (2^widthAll (width A (n x)) (l x) (g x)) (k x)

structure Valid (r : X → ℕ) (u : X → Word) (L l g k : X → ℕ) (E : Plans A n l g k) : Prop where
  bounded : ∀ x q, Bounded (E x q) (D x).time
  final : ∀ x q, (point q).length ≤ L x →
    ∀ step, step < (P).rounds (n x) →
    Final (rel (D x).G (b x) (slice (start (p := width A (n x)) rfl (l x) (g x))) step)
      (E x q) (D x).time
      (CandidateCheck.endpoint (D x).G (b x) (D x).c (D x).j (PMF.pure (0 : Fin 1)) 0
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
end OwfCommit.OpeningDevice
