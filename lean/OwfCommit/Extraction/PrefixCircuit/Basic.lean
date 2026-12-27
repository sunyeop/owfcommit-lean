import OwfCommit.Extraction.PrefixCircuit.Run
import OwfCommit.Extraction.PrefixCircuit.Reach
import OwfCommit.Extraction.QueryPrefix.Basic
import OwfCommit.Recording.Controller.PaddedLimits
import OwfCommit.Extraction.ChoiceCircuit.Codec






/-! The combined picker, recorder and honest prefix are uniform on the padded memory. -/
namespace OwfCommit.PrefixCircuit

open ClassicalInteraction NativeSenderOpening
open StackProgramCode StackProgramCompose
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth WordAlgorithmMul
open WordAlgorithmTrace (record)
open ResponseSamplerOption (encode)
open ResponseSamplerDriver (Driver Record)
open ResponseSamplerSpace (Limits capacity)
open ResponseSamplerCodec (Codec)
open ResponseSamplerSequence (earlierSteps)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open TargetReductionSchedule (Num)
open SelectedSourceIH (copyStart)
open MarkedDecomposition (componentCopies)
open ResponseSamplerDispatch (codec)
open RecorderControllerErase (Lists data projected)
open OperationalPooledCHV CHVPrefixExecution
open RecorderConstructionHistory (run step ticks)
open PrivateStopping (componentActive)
open HonestSuffixCode (point Point)
open MeasuredProgramPlan (Plan)
open SenderMachine (Program width observer)
open RecorderControllerConcrete (parameters)
open RecorderControllerPadded (operations)
open RecorderControllerNative (Routines)
open RecorderControllerSetup (installed)
open RecorderControllerDriver (driver)
open ResponseSamplerData (Serves)
open ResponseSamplerController (Controller)
open ChoiceCircuitCodec (save)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2800
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {X : Type} {r n k a b left right : X → ℕ} {u : X → Word}
  {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  {sign : X → Bool} (P : BitProtocol) (A : Program)
  {c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
  {j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1)}
  (hf : Secure f) (C : Code I) (W : WidthCode d)

local notation "G" => (fun x => parameters I f (n x) (h x) (sign x) (a x) P A)
local notation "X₀" => (fun x => (((G x).setup (b x)).input (b x)).native)
local notation "Q" => (fun x => installed (G x) (b x))
local notation "M" => (fun x => width A (n x)+left x+2+(right x+2))
local notation "i₀" => (fun x => componentCopies (ProtocolGrid.schedule I.wire f) (n x) (c x) (j x))
local notation "jobs" => (fun x (p : Pick (X₀ x)) (z : Point) =>
    QueryPrefix.pre A I f (n x) (k x) (left x) (right x) (i₀ x) p.site z)

variable {D : ∀ x, Driver (installed (parameters I f (n x) (h x) (sign x) (a x) P A) (b x)).circuit (Lists (installed (parameters I f (n x) (h x) (sign x) (a x) P A) (b x))) (2^(width A (n x)+left x+2+(right x+2))) (k x)}
    {U : ∀ x, Plan (Option (Pick (((parameters I f (n x) (h x) (sign x) (a x) P A).setup (b x)).input (b x)).native)) (2^(width A (n x)+left x+2+(right x+2))) (k x)}
    (H : Controller r u I f n (fun x => (installed (parameters I f (n x) (h x) (sign x) (a x) P A) (b x)).W)
      (D := fun x => (installed (parameters I f (n x) (h x) (sign x) (a x) P A) (b x)).circuit)
      (fun _ => id) D)
    (L : Num r u left) (R : Num r u right)
    (B : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (j x).val))

local notation "prior" => (fun x => run (((parameters I f (n x) (h x) (sign x) (a x) P A).setup (b x)).input (b x)).native (c x) (j x) (D x))
local notation "interval" => (fun x => ticks (((parameters I f (n x) (h x) (sign x) (a x) P A).setup (b x)).input (b x)).native (c x) (j x) (D x))
local notation "later" => (fun x => QueryPrefix.ticks I f (n x))

include C W H B J

theorem duration_code : Num r u (fun x => 4+(interval x+later x)) :=
  plus H.fit (number H.fit 4)
    (plus H.fit (ticks_code (T := X₀) (c := c) (j := j) C W H B J)
      (QueryPrefix.ticks_code C W f H.fit H.size))

include hf L R

theorem before : Work r u jobs later (fun _ => save) (fun _ => point) := by
  intro Y w v l p q E key payload
  exact QueryPrefix.serves_at (c := fun x => c (l x)) (j := fun x => j (l x))
    (site := fun x => (p x).site) (q := q) hf C W A E.fit (E.get H.size)
    (E.get H.clock.width) (E.get L) (E.get R) (E.get B) (E.get J)
    (ChoiceCircuitCodec.site E.fit key) payload

theorem serves (picker : Serves r u U (fun _ => 4) (fun _ => encode save)) :
    Serves r u (fun x => RecorderConstructionChoice.first (X₀ x)
      (U x) (prior x) (interval x) (jobs x)) (fun x => 4+(interval x+later x))
      (fun _ => encode (saved save point)) := by
  have mem : Num r u M := plus H.fit
    (plus H.fit (plus H.fit (SenderCircuitCode.initial A H.fit H.size).1 L) (number H.fit 2))
    (plus H.fit R (number H.fit 2))
  exact first_serves (T := X₀) (B := jobs) (P := prior) (code := fun _ => point) H.fit
    H.clock.width (ticks_code (T := X₀) (c := c) (j := j) C W H B J) picker
    (run_serves (T := X₀) (c := c) (j := j) hf C W H B J mem)
    (before (h := h) (sign := sign) (a := a) (b := b) (c := c) (j := j)
      P A hf C W H L R B J)

end
end OwfCommit.PrefixCircuit
