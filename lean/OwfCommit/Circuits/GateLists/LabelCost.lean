import OwfCommit.Circuits.GateLists.LabelLoadGenerator
import OwfCommit.Circuits.Interactions.InteractionCostBit

/-!
# Worst-case charge of the reversible operation in a sender run

Reserve the writer, bounded-prefix preparation and loader generation
time, the public X gates, their inverses and both placed label circuits
once per run, including an abort.
The previous interaction budget is kept in full. This estimate covers
the sender's labelling work. The protocol verification predicate belongs
to the challenger.
-/
namespace OwfCommit.CircuitLabel

open Turing
open FrontierCircuit (Device)
open UniformTuringMachine (Polynomial Runs)
open CircuitInteractionCost (work)
open CircuitInteractionCost.Bit (trace)
open CircuitSelector (Tables Source)
open WordAlgorithmGrowth (Poly const)
open StackProgramUnary (ones)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

def Timed {X : Type} (r : X → ℕ) (u v : X → Message) (time : ℕ → ℕ) : Prop :=
  ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine (Option Bool) Λ),
    Finite Λ ∧ ∀ x, Runs M (u x) (v x) (time (r x))

private theorem clock {X : Type} {r : X → ℕ} {u v : X → Message} (h : Polynomial r u v) :
    ∃ time : ℕ → ℕ, Timed r u v time ∧ Poly id time := by
  obtain ⟨Λ,I,M,finite,c,k,run⟩ := h
  exact ⟨fun n => c*(n+1)^k,⟨Λ,I,M,finite,run⟩,c,k,fun _ => le_rfl⟩

namespace Implementation

variable {A : Device} (L : Implementation A)

def charge (g h k : ℕ → ℕ) (n : ℕ) := g n + h n + k n + 2 * offset A n + L.cost n

theorem charge_poly {g h k : ℕ → ℕ} (G : Poly id g) (H : Poly id h) (K : Poly id k) :
    Poly id (L.charge g h k) :=
  (((G.add H).add K).add ((const id 2).mul (offset_poly A))).add L.cost_poly

theorem charge_bounds (g h k : ℕ → ℕ) (n : ℕ) (t : Transcript) (c : Message) :
    g n + h n + k n + ((L.load n t c (memoryBits A n)).length +
      (L.unload n t c (memoryBits A n)).length) + L.cost n ≤ L.charge g h k n := by
  obtain ⟨load,unload⟩ := L.load_length n t c (memoryBits A n)
  rw [charge,two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add load unload) _) _

def Budget (P : BitProtocol) : Prop :=
  ∃ (T : Tables) (H : T.Implements (Source.network A.network)) (g h k bound : ℕ → ℕ),
    H.replace A.network.denote = A.denote ∧
    Timed id ones L.layout g ∧
    Timed Public.n (available A) (fun x => publicWord A x.n x.transcript x.control) h ∧
    Timed Public.n (available A) L.loader k ∧
    Poly id (L.charge g h k) ∧ Poly id bound ∧
    ∀ n live z, z ∈ (trace A.network P n live).law.support →
      z.2.length ≤ P.rounds n + 4 ∧ work A.network T n z.2 + L.charge g h k n ≤ bound n

theorem total (P : BitProtocol) (rounds : Poly id P.rounds) : L.Budget P := by
  obtain ⟨T,H,bound,e,b,cost⟩ := CircuitInteractionCost.Bit.total A.network P rounds
  obtain ⟨g,runG,G⟩ := clock L.generated
  obtain ⟨h,runH,J⟩ := clock (prepare_time A)
  obtain ⟨k,runK,K⟩ := clock L.loader_generated
  have poly := L.charge_poly G J K
  refine ⟨T,H,g,h,k,fun n => bound n + L.charge g h k n,
    e.trans A.network_eq,runG,runH,runK,poly,b.add poly,?_⟩
  intro n live z hz
  obtain ⟨count,le⟩ := cost n live z hz
  exact ⟨count,Nat.add_le_add_right le _⟩

theorem constructed {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    L.Budget (protocol hf) :=
  L.total _ (StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds)

end Implementation
end
end OwfCommit.CircuitLabel
