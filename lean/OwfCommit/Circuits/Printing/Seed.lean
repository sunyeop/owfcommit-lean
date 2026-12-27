import OwfCommit.Circuits.Printing.BootIff
import OwfCommit.Circuits.Printing.RowsBase
import OwfCommit.Circuits.Printing.Packet

/-!
# Initial private state of the bit sender

Use the measured suffix rows of the length-uniform unitary as the
Kraus operators. Forgetting the measured address keeps exactly the
private register prepared by the original finite program.
-/
namespace OwfCommit.PrintedCircuit.Static.Origin

open ProverInstruments (State)
open SharedOpening (blankState)
open SharedOpeningProgram (Hardware)
open CircuitModel (machine)
open CircuitFreshSender (discard)
open InverterGateError (evolve)
open OutputChannel (Channel)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000
set_option maxRecDepth 3200

variable (A : Origin) (n : ℕ)

theorem seed_row (i : A.Path n) :
    A.row n i = (discard (A.call n).body (A.call n).valid).kraus i :=
  A.row_eq n i 0

def seedChannel : Channel (2^A.data n) (2^A.data n) where
  rank := 2^A.width n * 2^0
  kraus := A.row n
  complete := by
    rw [funext (A.seed_row n)]
    exact (discard (A.call n).body (A.call n).valid).complete

theorem seedChannel_eq :
    A.seedChannel n = discard (A.call n).body (A.call n).valid := by
  simp only [seedChannel,funext (A.seed_row n)]
  rfl

def state : State (2^A.data n) :=
  evolve (A.seedChannel n) (blankState 0)

theorem state_eq :
    A.state n = CircuitFreshSender.initial (A.call n).body (A.call n).valid := by
  rw [state,seedChannel_eq]
  rfl

variable (M : Hardware) {C : Copy (Boot.source M)} (h : C.Matches)

include h in
theorem boot_match (n : ℕ) :
    Rows.Match (Boot.call M n) (C.origin.call n)
      ((Boot.call M n).outcome.toEmbedding.trans (C.index n)) := by
  let S := Boot.call M n
  have eq (j : C.origin.Outcome n) : (C.origin.call n).column j = C.row n j :=
    C.origin.prepare.choose_spec.2 n j
  constructor
  · intro i
    exact (eq _).trans ((h.on n (S.outcome i)).trans (S.kraus i 0))
  · intro j miss
    apply (eq j).trans
    apply h.off n j
    rintro ⟨u,rfl⟩
    obtain ⟨i,rfl⟩ := S.outcome.surjective u
    exact miss ⟨i,rfl⟩

include h in
theorem state_boot (n : ℕ) :
    C.origin.state n = ((machine M).source n).port.initial := by
  rw [state_eq,← (boot_match M h n).initial_eq,← Packet.initial_eq,Boot.raw]
  rfl

end
end OwfCommit.PrintedCircuit.Static.Origin
