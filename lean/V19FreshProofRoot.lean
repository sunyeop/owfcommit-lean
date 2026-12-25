import V19FreshProofComplete
import V19FreshProofBudget
import V19SourceDeviceProofServe

/-! Coherent root-trial availability from the public schedule and
a sender program. All workspace and time choices are made internally
from computable polynomial bounds on the supplied classical context. -/
namespace OwfCommit.V19FreshProofPhysical

open ClassicalInteraction NativeSenderOpening TwoPhaseCommitment ProverInstruments
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub
open V19ResponderProofData (Serves Access)
open V19ResponderProofOption (encode)
open V19GaugeProof (Run)
open V19FreshProofTrial (trial length tail)
open V19FreshProofContinuation (after_serves terminal_serves)
open V19GuessProofPrefix (Place step span)
open V19UniformSender (memory width interpreter)
open V19PublicKey (Index)
open V19KeyInjection (Tape)
open V19TrialDilation (destination)
open V19FairTapeMachine (WidthCode)
open V19IndexedWireHash (Code)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local irreducible] V19Grid.schedule
variable {X : Type} {r k n l : X → ℕ} {u : X → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
  {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : V19UniformSender.Program)


  {t : X → Transcript} {m c : X → Message}
  {sign : X → Bool}

open V19FreshProofGuard (gated)
open V19FreshProofInstalled (eligible)
open V19FreshProofDevice (Captured)
open V19AdaptiveProofTrialData (Device Built)
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19GaugeProof.Emit (cellCode)
open V19MotionProof (Exact)
open private OwfCommit.V19PublicModel.positive from V19PublicModel

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "C₀" => interpreter.circuit P₀ A
local notation "U₀" => V19EndProofDilation.implementation P₀ A


local notation "positive₀" => OwfCommit.V19PublicModel.positive I f


open V19SourceDeviceProof (limit limit_code rootLast root_exact root_serves)
open V19FreshProofBudget (places budget)
open V19HonestProofBits (len)

include hf C W in
theorem available (input : Fits r u) (H : Computes r u (digits r))
    (N : Computes r u (digits n)) (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (O : Computes r u (fun x => [sign x])) :
    ∃ D : ∀ x, Device (width A (n x)) (F.width (n x)+1),
      Built r u D ∧ ∀ x, Captured (D x)
        (target (i := i) (h := h) (t := t) (m := m) (c := c) A sign x) := by
  let L x := (record (t x)).length + (m x).length + (c x).length
  have short : Poly r L := size input
    (plus input (plus input (len input T) (len input M)) (len input U))
  obtain ⟨B,D,b⟩ := places (f := f) C W A input H N short
  have costs := limit_code hf C W A input N J D
  obtain ⟨k,K,large,fit,bd,bits,tapes⟩ :=
    budget (i := i) (h := h) C W A input N costs
  let last (x : X) (z : Tape S₀ (n x)) (v : Transcript) (y : Message) :=
    rootLast hf C W A ⟨n x,i x,z,v,y,sign x⟩ (B x) (fit x) (large x) (positive₀ (h x))
  refine capture (i := i) (h := h) (L := L) hf C W A sign (fun _ => 0)
    bd tapes bits last input H N K J (number input 8) T M U ?_ ?_ ?_ ?_ ?_
  · intro x
    unfold L
    omega
  · intro x
    unfold L
    omega
  · intro x
    unfold L
    omega
  · intro x z v y ok
    exact root_exact hf C W A ⟨n x,i x,z,v,y,sign x⟩ (B x) (fit x) (large x)
      (positive₀ (h x)) (ok.trans (b x))
  · intro Y s v q z t' c' Q _ T' U'
    exact root_serves hf C W A
      (q := fun y => ⟨n (q y),i (q y),z y,t' y,c' y,sign (q y)⟩)
      (L := fun y => B (q y))
      (fun y => fit (q y)) (fun y => large (q y)) (fun y => positive₀ (h (q y)))
      Q.fit (Q.get N) (Q.get J) T' U' (Q.get O) (Q.get K) (Q.get D)

end
end OwfCommit.V19FreshProofPhysical
