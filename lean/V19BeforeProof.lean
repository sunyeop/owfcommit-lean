import V19BeforeProofCore
import V19BeforeProofPlan
import V19AfterProofPad

/-! The pre-selection interval uses the common padded memory and clock
for every site. Neither the physical law nor the command budget needs a
length assumption on the initial transcript or classical control. -/
namespace OwfCommit.V19BeforeProof

open ClassicalInteraction V19PublicKey
open V19UniformSender (Program width)
open V19TailProofCode (Point point)
open V19RecordProofSetup (rel installed)
open V19RecordProofConcrete (parameters)
open V19RecordProofPadded (embed)
open V19RecordProofNative (slice)
open V19ResponderProofLink (Live)
open V19SelectedSourceIH (copyStart jobs)
open V19ProtectedMiss (sitesAt)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19CHVPrefixExecution (Pick)
open V19MarkedDecomposition (componentCopies)
open V19ResponderProofOption (encode)
open V19ResponderProofData (Serves)
open V19RoutineProofCalc
open V19StackProofCode (Word)
open V19TargetProofSchedule (Num)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2900
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

section Physical
variable (A : Program) (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true)
  (sign : Bool) (a : ℕ) (P : BitProtocol) (b k left right : ℕ)

local notation "G" => parameters I f n h sign a P A
local notation "S" => V19Grid.schedule I.wire f
local notation "C₀" => (installed G b).circuit
local notation "X" => (((G).setup b).input b).native
local notation "e" => embed I f n h sign a P A left right

theorem live (i : Fin ((S).copies.count n)) (site : Fin (sitesAt I f n)) (q : Point)
    (bound : A.gates.fuel n ≤ k) (cap : output n 0 + pivots n (d n) ≤ k) :
    let R := rel G b (slice e) (copyStart I.wire f n i)
    Live R R id (pre A I f n k left right i site q) (ticks I f n)
      (V19HeavyParentInstrument.jobs (C := C₀) (V19Abort.rule I.wire f) n
        ((jobs I.wire f n h i).take site.val) (copyStart I.wire f n i) (some q)) :=
  V19AfterProofPad.pad_live (p := width A n) left right (V19AfterProofSize.pre_le I f n site)
    (raw_live A I f n h sign a P b k i site q bound cap)

theorem jobsAt (c : Fin ((S).componentsPred n+1)) (j : Fin ((S).repetitionsPred n+1))
    (p : Pick X) (q : Point)
    (bound : A.gates.fuel n ≤ k) (cap : output n 0 + pivots n (d n) ≤ k) :
    let i := componentCopies S n c j
    let R := rel G b (slice e) (copyStart I.wire f n i)
    Live R R id (pre A I f n k left right i p.site q) (ticks I f n)
      (V19CampaignProofChoice.jobsAt X c j p (some q)) :=
  V19AfterProofPad.pad_live (p := width A n) left right (V19AfterProofSize.pre_le I f n p.site)
    (raw_choice A I f n h sign a P b k q bound cap c j p)

end Physical

variable {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {X : Type} {r n k left right : X → ℕ} {u : X → Word}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {site : ∀ x, Fin (sitesAt I f (n x))} {q : X → Point}
include hf C W

theorem serves (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (L : Num r u left) (R : Num r u right) (J : Num r u (fun x => (i x).val))
    (S : Num r u (fun x => (site x).val)) (Q : Computes r u (fun x => point (q x))) :
    Serves r u (fun x => pre A I f (n x) (k x) (left x) (right x) (i x) (site x) (q x))
      (fun x => ticks I f (n x)) (fun _ => encode point) :=
  V19AfterProofPad.pad_serves (V19SendProofCode.initial A input N).1 L R K
    (V19JobProofEndpoint.clocks C W input N S).1
    (fun x => V19AfterProofSize.pre_le I f (n x) (site x))
    (V19JobProofEndpoint.pre_serves hf C W A input N K J S Q)

theorem serves_at {c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((V19Grid.schedule I.wire f).repetitionsPred (n x)+1)}
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (L : Num r u left) (R : Num r u right)
    (C₀ : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (j x).val))
    (S : Num r u (fun x => (site x).val)) (Q : Computes r u (fun x => point (q x))) :
    let idx := fun x => componentCopies (V19Grid.schedule I.wire f) (n x) (c x) (j x)
    Serves r u (fun x => pre A I f (n x) (k x) (left x) (right x) (idx x) (site x) (q x))
      (fun x => ticks I f (n x)) (fun _ => encode point) :=
  serves hf C W A input N K L R (V19TargetProofSelect.component f C W (c := c) (j := j)
    input N C₀ J) S Q

end
end OwfCommit.V19BeforeProof
