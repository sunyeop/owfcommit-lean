import OwfCommit.Arguments.Initialization.Edges

/-! Replay the completed graph repetitions in chronological order before
opening the selected edge. A failed check stops the remaining sends. -/
namespace OwfCommit.ProverInitializationRound

open ClassicalInteraction ProverInstruments HamiltonianProtocol GraphInteraction
open ArgumentReduction RelationExecution
open ProverInitializationScript (History Script readout probe)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical adaptive guarded sourcePhysical
  uniformFamily uniformGenerators uniformGenerator_polynomial)
open SenderMachine (memory width)
open SharedOpening (Word report observe decodeReport statementOutput)
open NPStreamRounds (bindLive relabel)
open ArgumentImplementationPad (Correct)
open GateStreamPaddingOpening (load adaptive_eq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open ProverInitializationEdges (edges)
open ProverInitializationCoins (bit)
open ProverInitializationChannel (channel)
open HeavyParentInstrument.Program (run_continueWith run_pure send)
variable {R : Relation} (A : Program R) (P : BitProtocol) (n : ℕ) (x : Message)
  (G : GraphInstance) (k j : ℕ)

local notation "H" => A.toHardware
local notation "D" => memory H n
local notation "U" => uniformFamily R
local notation "V" => (U).circuits A P n x G D
local notation "E" => Edge G.vertices
local notation "T" => Commitments G.vertices

variable (bound : A.gates.fuel n ≤ k)


def filter (b : Bool) (t : Commitments G.vertices) (o : Option (Message × Message)) :
    Option Message :=
  o.bind fun (w,c) => if WireSoundness.verifier P n G t b w then some c else none

def answer (b : Bool) (tc : T × Message) : Script D k (Option Message) :=
  (channel H n k (.answer n ⟨x,G,j,tc.1,tc.2,D⟩ b)).map (filter P n G b tc.1)

def stride (h : ℕ) := (edgeOrder h).length * (1+P.rounds n)

def all (c : Message) :=
  edges A P n x G k j (edgeOrder G.vertices) (fun _ => []) c

def round (c : Message) : Script D k (Option Message) :=
  (bit (width H n) k).bind 1 fun b =>
    (all A P n x G k j c).live (stride P n G.vertices) (answer A P n x G k j b)

def duration (h : ℕ) := 1 + (stride P n h + 1)

def rounds (c : Message) (a : ℕ) : Script D k (Option Message) :=
  Script.loop (duration P n G.vertices) (Script.step (round A P n x G k)) (some c) a

variable (coins : P.receiverCoins n ≤ k) (nonzero : 1 ≤ k)

include bound in
theorem answer_run (b : Bool) (tc : T × Message) (ρ : State D) :
    (answer A P n x G k j b tc).run 1 ρ =
      (NPStreamRounds.answer V (WireSoundness.verifier P n G) j tc.1 b tc.2).run ρ := by
  rw [answer,Script.map_run,ProverInitializationChannel.run H n k _ bound,
    NPStreamRounds.answer,NPStreamRounds.relabel_run]
  rfl

include bound coins nonzero

theorem valid_round (c : Message) : (round A P n x G k j c).Valid := by
  apply ((ProverInitializationCoins.valid (width H n) k 1 nonzero).map ProverInitializationCoins.single).bind
  intro b
  apply (ProverInitializationEdges.valid A P n x G k j bound coins _ _ _).live
  intro tc
  exact (ProverInitializationChannel.valid H n k _ bound).map _

theorem valid (c : Message) (a : ℕ) : (rounds A P n x G k c a).Valid := by
  apply Script.valid_loop
  intro i _ o
  cases o with
  | none => exact Script.valid_pure _
  | some c => exact valid_round A P n x G k i bound coins nonzero c

theorem round_run (c : Message) (ρ : State D) :
    (round A P n x G k j c).run (duration P n G.vertices) ρ =
      (OpeningCoinExecution.round V P n (WireSoundness.verifier P n G) j c).run ρ := by
  rw [round,duration,Script.bind_run,ProverInitializationCoins.bit_run _ _ nonzero,PMF.bind_map,
    OpeningCoinExecution.round,OpeningFairCoins.bit_run]
  apply congrArg (PMF.bind _)
  funext b
  dsimp only [Function.comp_apply]
  rw [Script.live_run,all,stride,ProverInitializationEdges.edges_run A P n x G k j bound coins,
    bindLive,run_continueWith]
  apply congrArg (PMF.bind _)
  funext ⟨o,σ⟩
  cases o with
  | none => exact (run_pure none σ).symm
  | some tc => exact answer_run A P n x G k j bound b tc σ

theorem rounds_run (c : Message) (a : ℕ) (ρ : State D) :
    (rounds A P n x G k c a).run (a * duration P n G.vertices) ρ =
      (OpeningCoinExecution.rounds V P n (WireSoundness.verifier P n G) c a).run ρ := by
  induction a with
  | zero =>
    rw [OpeningCoinExecution.rounds,run_pure]
    exact Script.loop_run_zero ..
  | succ a ih =>
    unfold rounds at ih ⊢
    rw [Script.loop_run_succ,ih,OpeningCoinExecution.rounds,bindLive,run_continueWith]
    apply congrArg (PMF.bind _)
    funext ⟨o,σ⟩
    cases o with
    | none => exact (Script.pure_run ..).trans (run_pure none σ).symm
    | some v => exact round_run A P n x G k a bound coins nonzero v σ

end
end OwfCommit.ProverInitializationRound
