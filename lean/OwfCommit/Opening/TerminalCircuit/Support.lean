import OwfCommit.Opening.OpeningTerminalExecution
import OwfCommit.Opening.OpeningRequestBudget

/-! A supported terminal position determines a selected slot. Every later
outcome of the retained suffix is then supported in that slot's original
wire law, including branches that abort. -/
namespace OwfCommit.TerminalCircuitSupport

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol
open NativeSenderOpening ProverInstruments ProverResponseLaw NPStreamSource
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

section General

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)
  (valid : PublicStop.Rule)

local notation "dim" => (gens A n).memory
local notation "slots" => NPGenerator.slots U gens D lengths A n
local notation "first" => OpeningCoinExecution.source U D A P n gens lengths
local notation "raw" => OpeningCoinExecution.sender U D A P n gens lengths
local notation "fixed" => NPStreamWire.circuit U D A P n gens
local notation "live" => valid.valid n
local notation "Ctrl" => U.Control A n

/-- Slot membership is tied to the actual reached transcript, classical
frame and conditional input density. -/
def Seen (s : ℕ) (frame : Frame Ctrl) (t : Transcript) (ρ : State dim) : Prop :=
  ∃ p : Position (fixed s) P n, some p ∈ (run (fixed s) P n live).support ∧
    p.control = some frame ∧ p.transcript = t ∧ p.state = ρ

theorem slot (positive : 0 < P.rounds n) (p : Position raw P n)
    (reached : some p ∈ (run raw P n live).support) :
    ∃ s : Fin slots, ∃ frame : Frame Ctrl, p.control = some frame ∧
      Seen U D A P n gens valid s.val frame p.transcript p.state := by
  let : NeZero slots := ⟨(NPGenerator.slots_pos U gens D lengths A n).ne'⟩
  let send := NPStreamControl.send U A P n (d := dim)
  let initial := (gens A n).initial
  have rawlaw := NPStreamSender.run_eq first initial send P n live positive
  change run raw P n live = _ at rawlaw
  rw [rawlaw,OpeningCoinExecution.source_run,NPStreamMixture.uniformProgram_law,
    PMF.mem_support_bind_iff] at reached
  obtain ⟨⟨o,ρ⟩,picked,arrived⟩ := reached
  obtain ⟨s,_,supported⟩ := (PMF.mem_support_bind_iff _ _ _).mp picked
  rcases o with _ | frame
  · simp at arrived
  simp only [Option.elim_some,PMF.mem_support_map_iff] at arrived
  obtain ⟨out,arrived,e⟩ := arrived
  rcases out with _ | q
  · cases e
  have eq : NPStreamSender.position first initial send P n frame ρ q = p := Option.some.inj e
  subst p
  let boot := NPStreamSource.program U D A P n gens s.val
  let y := NPStreamSender.position boot initial send P n frame ρ q
  refine ⟨s,q.control,rfl,y,?_,rfl,rfl,rfl⟩
  have law := NPStreamSender.run_eq boot initial send P n live positive
  change run (fixed s.val) P n live = _ at law
  rw [law,PMF.mem_support_bind_iff]
  exact ⟨(some frame,ρ),supported,(PMF.mem_support_map_iff _ _ _).mpr ⟨some q,arrived,rfl⟩⟩

variable {s : ℕ} {frame : Frame (U.Control A n)} {t : Transcript} {ρ : State (gens A n).memory}

theorem shape (positive : 0 < P.rounds n) (seen : Seen U D A P n gens valid s frame t ρ) :
    (edgeOrder frame.graph.vertices)[s]? = some frame.edge ∧ frame.edge ∉ frame.remaining := by
  unfold Seen at seen
  rcases seen with ⟨p,present,eq,_,_⟩
  obtain ⟨g,control,hit,rest⟩ :=
    NPStreamDensity.wire_frame U D A P n valid gens s positive p present
  cases Option.some.inj (control.symm.trans eq)
  exact ⟨hit,rest⟩

theorem member (seen : Seen U D A P n gens valid s frame t ρ) {o}
    (present : o ∈ (NPStreamWire.finish U A P n frame t ρ).support) :
    o ∈ (NPStreamWire.selected U D A P n valid gens s).support := by
  unfold Seen at seen
  rcases seen with ⟨p,arrives,control,rfl,rfl⟩
  rw [NPStreamWire.selected,PMF.mem_support_bind_iff]
  refine ⟨some p,arrives,?_⟩
  simp only [Option.elim_some,control]
  exact present

end General

end
end OwfCommit.TerminalCircuitSupport
