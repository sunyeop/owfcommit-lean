import OwfCommit.Circuits.AdaptiveTrials.Trial
import OwfCommit.Recording.TrialSubspace.Codec
import OwfCommit.Recording.RootCircuit.Installed
import OwfCommit.Recording.RootCircuit.GuardServe

/-! A measured root plan and its public controller give coherent
trial columns with the same complete, outcome-indexed action. The
presence bit and returned word can be read directly from those columns. -/
namespace OwfCommit.RootCircuitDevice

open ClassicalInteraction NativeSenderOpening
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub
open ResponseSamplerData (Serves Access)
open TrialSubspace (Run Same)
open RepairOperation (Exact)
open RootCircuitFine (fine)
open CoherentSimulationPad (port zeros)
open TrialWireLayout (Recorded)
open TrialWireNested (Tag)
open TrialWireFinish (CoarseBits)
open RootRepairGate (localRead)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse)
open AdaptiveTrialData (Device Built Tagged exact_zero same local_read)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {X : Type} {r k n p l : X → ℕ} {u : X → Word}

def Captured {b w : ℕ} (D : Device b (w+1)) (J : Instrument (Option (Bits w)) (2^b)) : Prop :=
  ∃ K : Instrument (Option (Bits w)) (2^b), Same K J ∧ Tagged D rfl K (cellCode w)

theorem Captured.coarse {b w : ℕ} {D : Device b (w+1)} {J : Instrument (Option (Bits w)) (2^b)}
    (h : Captured D J) :
  ∃ K : Instrument (Option (Bits w)) (2^b), Same K J ∧
    ∃ t : Tag K D.j, Recorded K (p := b) rfl t D.word ∧
      CoarseBits K t (localRead K id) (cellCode w) D.read := by
  obtain ⟨K,ok,t,recK,read⟩ := h
  exact ⟨K,ok,t,recK,local_read _ t _ _ rfl read⟩

theorem capture (P : ∀ x, Run (Option (Bits (n x))) (2^p x) (k x) (l x))
    (J : ∀ x, Instrument (Option (Bits (n x))) (2^p x))
    (input : Fits r u) (R : Computes r u (digits r)) (W : Computes r u (digits p))
    (K : Computes r u (digits k)) (T : Computes r u (digits l))
    (N : Computes r u (digits n)) (fit : ∀ x, n x + 1 ≤ k x)
    (ctrl : Serves r u (fun x => (P x).plan) l (fun x z => List.ofFn (cellCode (n x) z)))
    (ok : ∀ x, Exact (Function.Embedding.refl _) (P x).plan (l x) (J x)) :
    ∃ D : ∀ x, Device (p x) (n x+1), Built r u D ∧ ∀ x, Captured (D x) (J x) := by
  obtain ⟨D,ready,tagged⟩ := AdaptiveTrial.compile (p := p) (c := fun _ => 0)
    (q := fun x => n x + 1) (t := l) (fun x => (P x).plan) (fun x => cellCode (n x))
    input R W (number input 0) K T (plus input N (number input 1)) fit (fun x => (P x).bound) ctrl
  refine ⟨D,ready,?_⟩
  intro x
  have h := exact_zero _ _ (ok x)
  exact ⟨_,same _ _ _ h,tagged x rfl (J x) h⟩

end
end OwfCommit.RootCircuitDevice
