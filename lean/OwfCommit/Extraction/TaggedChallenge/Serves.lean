import OwfCommit.Extraction.TaggedChallenge.Plan
import OwfCommit.Recording.Construction.Wire

/-! The terminal generator receives only the encoded selected choice,
the ordered public transcript, and the in-budget sender coordinate. -/
namespace OwfCommit.TaggedChallenge

open ClassicalInteraction
open PublicHashKey (Index)
open SenderMachine (Program width)
open HonestSuffixCode (Point point payload)
open MeasuredProgramPlan (Plan Bounded)
open RecorderControllerConcrete (parameters)
open CHVPrefixExecution (Pick Tape)
open QuerySuffixSize (ticks limit)
open QuerySuffixRun (dim)
open RecorderConstructionPrefix (Completed)
open RecorderConstructionTag (Terminal tagged)
open RecorderConstructionSupport (Output)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open TargetReductionSchedule (Num)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open ChoiceCircuitCodec (save)
open HonestSuffixTape (pack)
open RecorderConstructionConnect (saved)
open ResponseSamplerOption (encode)
open ResponseSamplerData (Access Serves)
open MeasuredProgramSpec (record)

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    {T : Type} {r n a b k left right s t z : T → ℕ} {u : T → Word}
    {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true} {sign : Bool}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}

local notation "family" => (fun x : T =>
  (((parameters I f (n x) (normal x) sign (a x) P A).setup (b x)).input (b x)).native)
local notation "D₀" => (fun x : T => dim A (n x) (left x) (right x))

include hf C W

theorem serves
    (M : ∀ x, Plan (Option (Completed (family x))) (D₀ x) (k x))
    (E : ∀ x, Pick (family x) → Tape (n x) (d (n x)) → Point →
      Plan (Option (Bits (n x))) (D₀ x) (k x))
    (input : Fits r u) (N : Num r u n) (K : Num r u k) (S : Num r u s)
    (L : Num r u left) (R : Num r u right) (J : Num r u (fun x => (i x).val))
    (first : Serves r u M s (fun _ => encode (saved save payload)))
    (short : ∀ x, Short (normal x) sign (a x) P A (b x) (k x) (left x) (right x) (M x) (s x) (z x))
    (last : ∀ {Y : Type} {l : Y → ℕ} {v : Y → Word} (w : Y → T)
      (p : ∀ y, Pick (family (w y))) (τ : ∀ y, Tape (n (w y)) (d (n (w y)))) (q : Y → Point),
      Access r u l v w → Computes l v (fun y => save (p y)) →
      Computes l v (fun y => pack (τ y)) → Computes l v (fun y => point (q y)) →
      (∀ y, (point (q y)).length ≤ limit A I f (n (w y)) (z (w y))) →
      Serves l v (fun y => E (w y) (p y) (τ y) (q y)) (fun y => t (w y)) (fun _ => record)) :
    Serves r u (fun x => run (normal x) sign (a x) P A (b x) (k x) (left x) (right x)
      (i x) (M x) (s x) (E x)) (fun x => s x + (ticks I f (n x)+t x)) (fun _ => record) := by
  let B := fun x => after (normal x) sign (a x) P A (b x) (k x) (left x) (right x) (i x) (E x)
  refine RecorderConstructionWire.finish family (fun _ => point) (M := M) (E := B)
    (t := fun x => ticks I f (n x)+t x) input N K S first ?_
  intro Y l v w p τ q H out code tape coord
  have sites := ChoiceCircuitCodec.site (c := p) H.fit code
  have short' := fun y => short (w y) (p y) (τ y) (q y) (out y)
  refine QuerySuffixRun.serves hf C W A
    (i := fun y => i (w y)) (site := fun y => (p y).site) (q := q)
    (z := fun y => z (w y)) (t := fun y => t (w y))
    (fun y => E (w y) (p y) (τ y)) H.fit (H.get N) (H.get K)
    (H.get L) (H.get R) (H.get J) sites coord short' ?_
  intro Z r' u' g x G codeX bound
  exact last _ (fun y => p (g y)) (fun y => τ (g y)) x
    (H.trans G) (G.get code) (G.get tape) codeX bound

end
end OwfCommit.TaggedChallenge
