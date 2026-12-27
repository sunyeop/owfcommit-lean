import OwfCommit.Arguments.Initialization.Round

/-! The earlier repetitions and the partial row before the selected edge.
A fixed time limit allows different statement and graph sizes. -/
namespace OwfCommit.ProverInitializationPrefix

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

open NPStreamSource (Frame)
open HeavyParentInstrument.Program (run_continueWith run_pure)
open ProverInitializationRound (duration stride rounds)
open SequentialSoundness (logSquaredRounds)
open NPOnlineSchedule (decode decode_lt)
open NPGenerator (coinCount statement)
open ProverInitializationCoins (fair)

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (A : Program R) (P : BitProtocol) (n k : ℕ)
local notation "H" => A.toHardware
local notation "pbits" => width H n
local notation "mem" => memory H n
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "cc" => coinCount U gen D len A n
local notation "time" => logSquaredRounds n
local notation "raw" => OpeningCoinExecution.source U D A P n gen len

open private OwfCommit.OpeningCoinExecution.chosen from OwfCommit.Opening.OpeningCoinExecution

variable (x : Message) (v j : ℕ)
local notation "G" => D.target n x
local notation "S" => Script mem k (Option (Frame Message))

def frame (Y : GraphInstance) (e : Edge Y.vertices) (tc : Commitments Y.vertices × Message) :
    Frame Message :=
  ⟨x,Y,j,e,tc.1,(edgeOrder Y.vertices).drop (v+1),tc.2⟩

def partialRow (c : Message) : S :=
  let es := (edgeOrder (G).vertices).take v
  match (edgeOrder (G).vertices)[v]? with
  | none => Script.pure none
  | some e => ((ProverInitializationEdges.edges A P n x G k j es (fun _ => []) c).map
      (Option.map (frame x v j G e))).limit (es.length * (1+P.rounds n))

def before : S :=
  (rounds A P n x G k ((U).start A n x G) j).live (j * duration P n (G).vertices)
    (partialRow D A P n k x v j)

def span (h : ℕ) := j * duration P n h + stride P n h

def prior : S :=
  (fair pbits k time).bind 1 fun b =>
    (decode time b).elim (Script.pure none) (fun a =>
      (before D A P n k x v a).limit (span P n a (G).vertices))

variable (bound : A.gates.fuel n ≤ k) (coins : P.receiverCoins n ≤ k)
    (nonzero : 1 ≤ k) (countdown : logSquaredRounds n ≤ k)

include bound coins in
theorem partial_valid (c : Message) : (partialRow D A P n k x v j c).Valid := by
  unfold partialRow
  dsimp only
  cases (edgeOrder (G).vertices)[v]? with
  | none => exact Script.valid_pure _
  | some e =>
    exact ((ProverInitializationEdges.valid A P n x G k j bound coins _ _ c).map _).limit _

include bound coins in
theorem partial_run (c : Message) (ρ : State mem) :
    (partialRow D A P n k x v j c).run (stride P n (G).vertices) ρ =
      (OpeningCoinExecution.earlier U D A P n x v j c).run ρ := by
  unfold partialRow OpeningCoinExecution.earlier
  dsimp only
  cases (edgeOrder (G).vertices)[v]? with
  | none => exact (Script.pure_run ..).trans (run_pure _ _).symm
  | some e =>
    have le : ((edgeOrder (G).vertices).take v).length * (1 + P.rounds n) ≤ stride P n (G).vertices :=
      Nat.mul_le_mul_right _ (by rw [List.length_take]; exact min_le_right _ _)
    rw [Script.limit_run _ le,Script.map_run,ProverInitializationEdges.edges_run A P n x G k j bound coins,
      NPStreamRounds.relabel_run]
    rfl

include bound coins nonzero

theorem before_valid : (before D A P n k x v j).Valid :=
  (ProverInitializationRound.valid A P n x G k bound coins nonzero _ _).live _
    (partial_valid D A P n k x v j bound coins)

theorem before_run (ρ : State mem) :
    (before D A P n k x v j).run (span P n j (G).vertices) ρ =
      (OwfCommit.OpeningCoinExecution.chosen U D A P n x v j).run ρ := by
  rw [before,span,Script.live_run,ProverInitializationRound.rounds_run A P n x G k bound coins nonzero,
    OwfCommit.OpeningCoinExecution.chosen,bindLive,run_continueWith]
  apply congrArg (PMF.bind _)
  funext ⟨o,σ⟩
  cases o with
  | none => exact (run_pure none σ).symm
  | some c => exact partial_run D A P n k x v j bound coins c σ

include countdown

theorem prior_valid : (prior D A P n k x v).Valid := by
  apply (ProverInitializationCoins.valid pbits k time countdown).bind
  intro b
  cases decode time b with
  | none => exact Script.valid_pure _
  | some a => exact (before_valid D A P n k x v a bound coins nonzero).limit _

theorem prior_run {m : ℕ} (ok : ∀ a, a < time → span P n a (G).vertices ≤ m)
    (ρ : State mem) :
    (prior D A P n k x v).run (1+m) ρ =
      (OpeningCoinExecution.prior U D A P n x v).run ρ := by
  rw [prior,Script.bind_run,ProverInitializationCoins.run _ _ _ countdown,PMF.bind_map,
    OpeningCoinExecution.prior,OpeningFairCoins.countdown_run,
    ← NPOnlineSchedule.pick_tape,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext b
  dsimp only [Function.comp_apply]
  cases eq : decode time b with
  | none => exact (Script.pure_run ..).trans (run_pure _ _).symm
  | some a =>
    dsimp only [Option.elim_some]
    rw [Script.limit_run _ (ok a (decode_lt eq))]
    exact before_run D A P n k x v a bound coins nonzero ρ

end
end OwfCommit.ProverInitializationPrefix
