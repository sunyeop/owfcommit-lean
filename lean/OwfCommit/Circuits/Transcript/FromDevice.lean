import OwfCommit.Circuits.Transcript.FromHardware

/-!
# A recorder for every generated device

The first polynomial bounds the packets of the original interaction.
Only after fixing that bound do we compute the work-space polynomial
for its bounded loader. This second polynomial affects the bank width,
never the length allowed at the original port.
-/
namespace OwfCommit.TranscriptCircuit

open FrontierCircuit (Device)
open FreshAncilla (restrict hardware_eq)
open CircuitOracle (addBits)
open AdaptiveVerifierProgram (request)
open TranscriptBridge.Terminal (Writer)
open GuessCircuitCost (Round)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3100

theorem install_device (D : Device) (W : Writer) (a t : ℕ) :
    ∃ (E : Device) (c k : ℕ), (∀ n, capacity a t n ≤ capacity c k n) ∧
      ∀ J : Round, 2^Nat.clog 2 J.d = J.d →
        Records D E J (bankWidth c k J.n J.size)
          (fun z => addBits (mask W (capacity c k J.size) J.n J.i z)) (capacity a t J.size) := by
  let M := (restrict D a t).toHardware
  have p : Poly id (capacity a t) := ⟨a,t,fun _ => le_rfl⟩
  have q : Poly id M.gates.fuel := ⟨M.gates.coefficient,M.gates.degree,fun _ => le_rfl⟩
  obtain ⟨c,k,le⟩ := p.add q
  have fit (n) : capacity a t n ≤ capacity c k n := (Nat.le_add_right _ _).trans (le n)
  have room (n) : M.gates.fuel n ≤ capacity c k n := (Nat.le_add_left _ _).trans (le n)
  obtain ⟨E,run⟩ := Request.widen M W room
  refine ⟨E,c,k,fit,?_⟩
  intro J d hist ph len
  let x : Request c k := ⟨request J hist ph,d,len.trans (fit _)⟩
  have h : (CircuitModel.machine M).act J.size J.d (request J hist ph).encode =
      D.denote.act J.size J.d (request J hist ph).encode :=
    hardware_eq D a t (request J hist ph) len
  rw [← h]
  intro r i ρ K z
  refine Attaches.congr (run x) ?_ i ρ K z
  cases ph <;> first | rfl | exact blank_update _

end
end OwfCommit.TranscriptCircuit
