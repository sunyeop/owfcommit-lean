import V19MiddleProofPlan
import V19BranchProofEndpoint
import V19CampaignProofWire

/-! Synthesize the prefix from any readable setup. A row query sees
the selected site and the starting coordinate through the codec of
the setup output, and carries the full saved choice forward. -/
namespace OwfCommit.V19MiddleProofUniform

open ClassicalInteraction
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program width)
open V19TailProofCode (Point point payload)
open V19RecordProofConcrete (parameters)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19RecordProofPadded (embed)
open V19BranchProofNative (query ticks Enough)
open V19CampaignProofPrefix (Start Completed RowPlan beginRun readPrefix prefixPlan)
open V19CampaignProofSupport (Output)
open V19CHVPrefixExecution (Tape Pick Coord Schedule target)
open V19FlowProofPlan (Plan Bounded)
open V19EmitProofRows (rows coin)
open V19PropagateProof (runQueries precision precision_pos)
open V19SourceExtraction (pivots labelWidth)
open V19MarkedDecomposition (componentCopies)
open V19JobProofSource (selected)
open V19ProtectedMiss (sitesAt)
open V19FlowProofExtend (extend)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open V19MiddleProofPlan (current dim Setup branch run)
open V19StackProofCode (Word)
open V19RoutineProofCalc
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Serves)
open V19ResponderProofOption (encode)
open V19CampaignProofConnect (saved)
open V19PickProofCodec (save)

variable (sign : Bool) (cfg : V19CHVDiscreteCut.Parameters) (t : ℕ)
    {T : Type} {r n a b k left right s : T → ℕ} {u : T → Word}
    (h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)
    {c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((V19Grid.schedule I.wire f).repetitionsPred (n x)+1)}
    (cut : ∀ x, Fin (pivots (n x) (d (n x))+1))
    {U : ∀ x, Setup I f P A (n x) (h x) sign (a x) (b x) (k x) (left x) (right x)}
    {y : ∀ x, Bits (labelWidth (n x) (d (n x)))}

local notation "X" => (fun i => current I f P A (n i) (h i) sign (a i) (b i))
local notation "branches" => (fun i => branch hf C W P A (n i) (h i) sign (a i) (b i)
  (c i) (j i) cfg t (k i) (cut i) (left i) (right i) (y i))
local notation "plan" => (fun i => run hf C W P A (n i) (h i) sign (a i) (b i)
  (c i) (j i) cfg t (k i) (cut i) (left i) (right i) (U i) (s i) (y i))
local notation "time" => (fun i => ticks (pivots (n i) (d (n i))) (cut i).val)

include W in
theorem clock (input : Fits r u) (N : Num r u n)
    (Cut : Num r u (fun x => (cut x).val)) (S : Num r u s) :
    Num r u (fun x => s x + time x) :=
  V19RoutineProofJoin.plus input S (V19BranchProofSchedule.clock W cut input N Cut)

theorem serves (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (Cut : Num r u (fun x => (cut x).val)) (Y : Computes r u (fun x => List.ofFn (y x)))
    (J : Num r u left) (G : Num r u right) (S : Num r u s)
    (first : Serves r u U s (fun _ => encode (saved save point))) :
    Serves r u plan (fun x => s x + time x) (fun _ => encode (saved save payload)) := by
  refine V19CampaignProofWire.rows X (fun _ => point) (U := U) (P := branches)
    (t := time) input K S first ?_
  intro Z l v w p q H _ O Q
  have site := V19PickProofCodec.site (c := p) H.fit O
  exact V19BranchProofEndpoint.serves hf C W P A cfg t (fun i => h (w i))
    (fun i => cut (w i)) (c := fun i => c (w i)) (j := fun i => j (w i))
    (site := fun i => (p i).site) (q := q) (y := fun i => y (w i))
    H.fit (H.get N) (H.get K) (H.get D) (H.get B) site (H.get Cut) Q
    (H.get Y) (H.get J) (H.get G)

end
end OwfCommit.V19MiddleProofUniform
