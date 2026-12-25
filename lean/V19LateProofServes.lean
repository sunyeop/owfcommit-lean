import V19LateProofPlan
import V19CampaignProofWire

/-! The terminal generator receives only the encoded selected choice,
the ordered public transcript, and the in-budget sender coordinate. -/
namespace OwfCommit.V19LateProof

open ClassicalInteraction
open V19PublicKey (Index)
open V19UniformSender (Program width)
open V19TailProofCode (Point point payload)
open V19FlowProofPlan (Plan Bounded)
open V19RecordProofConcrete (parameters)
open V19CHVPrefixExecution (Pick Tape)
open V19AfterProofSize (ticks limit)
open V19AfterProofRun (dim)
open V19CampaignProofPrefix (Completed)
open V19CampaignProofTag (Terminal tagged)
open V19CampaignProofSupport (Output)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19TargetProofSchedule (Num)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19PickProofCodec (save)
open V19TailProofTape (pack)
open V19CampaignProofConnect (saved)
open V19ResponderProofOption (encode)
open V19ResponderProofData (Access Serves)
open V19FlowProofSpec (record)

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    {T : Type} {r n a b k left right s t z : T → ℕ} {u : T → Word}
    {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true} {sign : Bool}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}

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
  refine V19CampaignProofWire.finish family (fun _ => point) (M := M) (E := B)
    (t := fun x => ticks I f (n x)+t x) input N K S first ?_
  intro Y l v w p τ q H out code tape coord
  have sites := V19PickProofCodec.site (c := p) H.fit code
  have short' := fun y => short (w y) (p y) (τ y) (q y) (out y)
  refine V19AfterProofRun.serves hf C W A
    (i := fun y => i (w y)) (site := fun y => (p y).site) (q := q)
    (z := fun y => z (w y)) (t := fun y => t (w y))
    (fun y => E (w y) (p y) (τ y)) H.fit (H.get N) (H.get K)
    (H.get L) (H.get R) (H.get J) sites coord short' ?_
  intro Z r' u' g x G codeX bound
  exact last _ (fun y => p (g y)) (fun y => τ (g y)) x
    (H.trans G) (G.get code) (G.get tape) codeX bound

end
end OwfCommit.V19LateProof
