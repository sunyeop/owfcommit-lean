import OwfCommit.Recording.RootCircuit.Complete
import OwfCommit.Recording.RootCircuit.Budget
import OwfCommit.Recording.SourceCircuit.Serve

/-! Coherent root-trial availability from the public schedule and
a sender program. All workspace and time choices are made internally
from computable polynomial bounds on the supplied classical context. -/
namespace OwfCommit.RootCircuitPhysical

open ClassicalInteraction NativeSenderOpening TwoPhaseCommitment ProverInstruments
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub
open ResponseSamplerData (Serves Access)
open ResponseSamplerOption (encode)
open TrialSubspace (Run)
open RootCircuitTrial (trial length tail)
open RootCircuitContinuation (after_serves terminal_serves)
open GuessCircuitPrefix (Place step span)
open SenderMachine (memory width interpreter)
open PublicHashKey (Index)
open KeyInjection (Tape)
open TrialDilation (destination)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local irreducible] ProtocolGrid.schedule
variable {X : Type} {r k n l : X → ℕ} {u : X → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
  {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : SenderMachine.Program)


  {t : X → Transcript} {m c : X → Message}
  {sign : X → Bool}

open RootCircuitGuard (gated)
open RootCircuitInstalled (eligible)
open RootCircuitDevice (Captured)
open AdaptiveTrialData (Device Built)
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open TrialSubspace.Emit (cellCode)
open RepairOperation (Exact)
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "C₀" => interpreter.circuit P₀ A
local notation "U₀" => SenderMemoryDilation.implementation P₀ A


local notation "positive₀" => OwfCommit.PublicModel.positive I f


open SourceCircuit (limit limit_code rootLast root_exact root_serves)
open RootCircuitBudget (places budget)
open HonestImplementationBits (len)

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
end OwfCommit.RootCircuitPhysical
