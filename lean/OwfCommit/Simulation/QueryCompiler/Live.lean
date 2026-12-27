import OwfCommit.Simulation.QueryCompiler.Clock
import OwfCommit.Simulation.RoundSchedule.Traffic

/-! At every verifier call in every replay, the same fixed query machine
runs within a polynomial clock evaluated at public round size. -/
namespace OwfCommit.VerifierQueryLive

open StackProgramCompose (Outputs)
open WordAlgorithmGrowth (Poly self)
open VerifierQueryPacket (Call Stage result encode phase)
open VerifierQueryClock (Permitted machines)
open RoundScheduleTraffic (Within budget)
open RoundScheduleControl (Draw State command lastPhase slot replay)
open UniformWordMachine (Machine)
open AdaptiveVerifierProgram (Program request)
open AdaptiveVerifierQuery (Phase)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {P : BitProtocol} {J : Round}

/-- This address needs only the cursor, the current transcript and the
presence of a challenge result. It is used when the command issues a call. -/
def stage (s : State J) : Stage J :=
  if h : s.cursor < entries J.h then .reply ⟨s.cursor,h⟩ s.current
  else if s.cursor = entries J.h then .challenge
  else if s.result.isSome then .deliver else .abort

def packet (D : Draw P J) (s : State J) : Call P := ⟨J,D,s.saved,stage s⟩

theorem packet_valid {U B : Round → ℕ} (D : Draw P J) (s : State J)
    (h : Within (U J) (B J) (P.rounds J.n) s) : Permitted U B (packet D s) := by
  refine ⟨fun e => (h.saved.small e).length,fun e => (h.saved.small e).widths,
    h.saved.failure,?_⟩
  intro i t ht
  change stage s = .reply i t at ht
  unfold stage at ht
  split_ifs at ht
  have e := (Stage.reply.inj ht).2
  subst t
  exact ⟨h.current.length,h.current.widths⟩

theorem phase_eq (D : Draw P J) (s : State J) (p : Phase)
    (issued : (command D s).phase = some p) :
    phase D s.saved (stage s) = p := by
  unfold stage
  simp only [command] at issued
  split
  · rename_i he
    simp only [dite_eq_left he] at issued
    split at issued
    · exact Option.some.inj issued
    · contradiction
  · rename_i he
    simp only [dite_eq_right he] at issued
    split
    · rename_i hc
      simp only [ite_eq_left hc] at issued
      split at issued
      · contradiction
      · exact Option.some.inj issued
    · rename_i hc
      simp only [ite_eq_right hc] at issued
      split at issued
      · cases hb : s.result with
        | none =>
          rw [hb,lastPhase] at issued
          exact Option.some.inj issued
        | some b =>
          rw [hb,lastPhase] at issued
          split at issued
          · exact Option.some.inj issued
          · contradiction
      · contradiction

theorem exact_query (D : Draw P J) (s : State J) (p : Phase)
    (issued : (command D s).phase = some p) :
    result (packet D s) = (request J s.saved p).encode := by
  rw [← phase_eq D s p issued]
  rfl

def Correct (A : Program) (P : BitProtocol) (M V : Machine) :=
  ∀ (J : Round) (D : Draw P J) (hist : List (Bits (slot A J))),
    let s := replay A D hist
    let input := encode (packet D s)
    Outputs V J.size input (D.message s.saved) ∧
      ∀ p, (command D s).phase = some p → Outputs M J.size input (request J s.saved p).encode

attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "Protocol" => PublicTheorem.protocol I.wire f

theorem controller (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program) :
    ∃ M V : Machine, Correct A Protocol M V := by
  obtain ⟨U,u,h⟩ := RoundScheduleTraffic.guard hf C W
  have n := WordAlgorithmJoin.size RoundInputCodeInput.roomFor RoundInputCodeInput.parameter
  have a : Poly Round.size (fun J => U J.n) := u.compose (a := Round.n) n
  have b : Poly Round.size (budget A) := (self _).fuel (SenderMachine.observer A)
  obtain ⟨M,V,m⟩ := machines (HonestImplementationEndpoint.machine hf C W) a b
  refine ⟨M,V,?_⟩
  intro J D hist
  let s := replay A D hist
  have valid := RoundScheduleTraffic.history A D (h _) hist
  obtain ⟨Q,R⟩ := m (packet D s) (packet_valid D s valid)
  refine ⟨R,fun p issued => ?_⟩
  rw [← exact_query D s p issued]
  exact Q

end
end OwfCommit.VerifierQueryLive
