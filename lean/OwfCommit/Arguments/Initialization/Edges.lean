import OwfCommit.Arguments.Initialization.Coins
import OwfCommit.Arguments.Initialization.Rounds

/-! A list of edges driven by a fixed stride. The current transcript table
is read before each send, then updated at the chosen edge on completion. -/
namespace OwfCommit.ProverInitializationEdges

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

open ProverInitializationCoins (fair)
open ProverInitializationRounds (rounds)
variable {R : Relation} (A : Program R) (P : BitProtocol) (n : ℕ) (x : Message)
  (G : GraphInstance) (k j : ℕ)

local notation "H" => A.toHardware
local notation "D" => memory H n
local notation "U" => uniformFamily R
local notation "V" => (U).circuits A P n x G D
local notation "E" => Edge G.vertices
local notation "T" => Commitments G.vertices

variable (bound : A.gates.fuel n ≤ k)

variable (coins : P.receiverCoins n ≤ k)

def store (e : E) (t : T) (result : Option (Transcript × Message)) : Option (T × Message) :=
  result.map fun (s,c') => (Function.update t e s,c')

def one (e : E) (tc : T × Message) : Script D k (Option (T × Message)) :=
  (fair (width H n) k (P.receiverCoins n)).bind 1 fun r =>
    (rounds A P n x G k j e tc.1 r (P.rounds n) [] tc.2).map (store G e tc.1)

def edge (es : List E) (i : ℕ) (tc : T × Message) : Script D k (Option (T × Message)) :=
  es[i]?.elim (Script.pure none) (fun e => one A P n x G k j e tc)

def edges (es : List E) (t : T) (c : Message) : Script D k (Option (T × Message)) :=
  Script.loop (1+P.rounds n) (Script.step (edge A P n x G k j es)) (some (t,c)) es.length

theorem tail (e : E) (es : List E) :
    (fun i => Script.step (edge A P n x G k j (e::es)) (i+1)) =
    Script.step (edge A P n x G k j es) := by
  funext i tc
  cases tc <;> simp [Script.step,edge]

include bound coins

theorem valid (es : List E) (t : T) (c : Message) :
    (edges A P n x G k j es t c).Valid := by
  apply Script.valid_loop
  intro i hi tc
  cases tc with
  | none => exact Script.valid_pure _
  | some tc =>
    simp only [Script.step,Option.elim_some,edge,List.getElem?_eq_getElem hi,one]
    exact (ProverInitializationCoins.valid _ _ _ coins).bind _ fun r =>
      (ProverInitializationRounds.valid A P n x G k j bound _ _ _ _ _ _).map _

theorem edges_run (es : List E) (t : T) (c : Message) (ρ : State D) :
    (edges A P n x G k j es t c).run (es.length * (1+P.rounds n)) ρ =
      (OpeningCoinExecution.edges V P n j es t c).run ρ := by
  induction es generalizing t c ρ with
  | nil =>
    rw [OpeningCoinExecution.edges,HeavyParentInstrument.Program.run_pure]
    exact Script.loop_run_zero ..
  | cons e es ih =>
    let F := Script.step (edge A P n x G k j (e::es))
    have first := Script.loop_run_first (1+P.rounds n) F (some (t,c)) es.length ρ
    unfold F at first
    rw [tail] at first
    rw [edges,List.length_cons,first,OpeningCoinExecution.edges,OpeningFairCoins.tape_run]
    have eq : Script.step (edge A P n x G k j (e::es)) 0 (some (t,c)) =
        one A P n x G k j e (t,c) := rfl
    rw [eq,one,Script.bind_run,ProverInitializationCoins.run _ _ _ coins,PMF.bind_map,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext r
    dsimp only [Function.comp_apply]
    rw [Script.map_run,ProverInitializationRounds.run A P n x G k j bound,PMF.bind_map,
      bindLive,HeavyParentInstrument.Program.run_continueWith]
    apply congrArg (PMF.bind _)
    funext ⟨o,σ⟩
    rcases o with _ | ⟨s,c'⟩
    · exact (Script.loop_run_none _ _ _ _).trans (HeavyParentInstrument.Program.run_pure none σ).symm
    · exact ih _ _ _

end
end OwfCommit.ProverInitializationEdges
