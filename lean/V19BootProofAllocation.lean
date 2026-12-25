import V19BootProofPrefix

/-! A polynomial scheduling reserve, uniform over every possible measured
source word. The capacity estimate does not use any support restriction. -/
namespace OwfCommit.V19BootProofAllocation

open ClassicalInteraction ProverInstruments HamiltonianProtocol GraphInteraction
open ArgumentReduction RelationExecution
open V19BootProofScript (History Script readout probe)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical adaptive guarded sourcePhysical
  uniformFamily uniformGenerators uniformGenerator_polynomial)
open V19UniformSender (memory width)
open V19SharedOpening (Word report observe decodeReport statementOutput)
open V19NPStreamRounds (bindLive relabel)
open V19BridgeProofPad (Correct)
open V19GateStreamPaddingOpening (load adaptive_eq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open V19NPStreamSource (Frame)
open V19HeavyParentInstrument.Program (run_continueWith run_pure)
open V19BootProofRound (duration stride rounds)
open SequentialSoundness (logSquaredRounds)
open V19NPOnlineSchedule (decode decode_lt)
open V19NPGenerator (coinCount statement)
open V19BootProofCoins (fair)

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
local notation "raw" => V19OpeningCoinExecution.source U D A P n gen len

open V19BootProofPrefix (span)

def top : {v : ℕ × ℕ // ∀ n (x : Message), x.length ≤ (gen A n).width →
    (D.target n x).vertices ≤ v.1 * (n+1)^v.2} :=
  Classical.choice (show Nonempty _ from by
    obtain ⟨c,l,width⟩ := uniformGenerator_polynomial A
    obtain ⟨b,a,g⟩ := D.target_polynomial_on_bound c l
    exact ⟨⟨(b,a),fun n x h => g n x (h.trans (width n))⟩⟩)

def vertices := (top D A).val.1 * (n+1)^(top D A).val.2
def slotWidth := 1 + A.gates.fuel n + P.receiverCoins n + time + cc
def rowSteps := (vertices D A n)^2 * (1 + P.rounds n)
def prefixSteps := time * (1 + (rowSteps D A P n + 1)) + rowSteps D A P n
def calls := 1 + (1 + (1 + prefixSteps D A P n)) + 1

theorem room (y : V19NPGenerator.Output (gen A n).width) {j : ℕ} (lt : j < time) :
    span P n j (D.target n (statement y)).vertices ≤ prefixSteps D A P n := by
  have le : (statement y).length ≤ (gen A n).width := by
    rw [statement,List.length_ofFn]
    exact Nat.le_of_lt_succ y.1.isLt
  have b := (top D A).property n _ le
  have count : (edgeOrder (D.target n (statement y)).vertices).length ≤ (vertices D A n)^2 := by
    rw [ProtocolCost.edgeOrder_length]
    exact (ProtocolCost.card_edges_le _).trans (Nat.pow_le_pow_left b 2)
  unfold span prefixSteps duration stride rowSteps
  gcongr

structure Fits : Prop where
  fuel : A.gates.fuel n ≤ k
  reply : P.receiverCoins n ≤ k
  nonzero : 1 ≤ k
  clock : time ≤ k
  edge : cc ≤ k

theorem fits : Fits D A P n (slotWidth D A P n) := by
  unfold slotWidth
  constructor <;> omega

def source : Script mem k (Option (Frame Message)) :=
  (fair pbits k cc).bind 1 fun r =>
    (V19BootProofChannel.start H n k).bind 1 fun y =>
      V19BootProofPrefix.prior D A P n k (statement y) (PermutationDecoder.binary _ r).val

theorem valid (fit : Fits D A P n k) : (source D A P n k).Valid := by
  apply (V19BootProofCoins.valid pbits k cc fit.edge).bind
  intro r
  apply (V19BootProofChannel.source_valid H n k fit.fuel).bind
  intro y
  exact V19BootProofPrefix.prior_valid D A P n k _ _ fit.fuel fit.reply fit.nonzero fit.clock

theorem source_run (fit : Fits D A P n k) (ρ : State mem) :
    (source D A P n k).run (1 + (1 + (1 + prefixSteps D A P n))) ρ = (raw).run ρ := by
  rw [source,Script.bind_run,V19BootProofCoins.run _ _ _ fit.edge,PMF.bind_map,
    V19OpeningCoinExecution.source,V19OpeningFairCoins.tape_run]
  apply congrArg (PMF.bind _)
  funext r
  dsimp only [Function.comp_apply]
  rw [Script.bind_run,V19BootProofChannel.source_run n k A fit.fuel,run_continueWith]
  apply congrArg (PMF.bind _)
  funext ⟨y,σ⟩
  exact V19BootProofPrefix.prior_run D A P n k _ _ fit.fuel fit.reply fit.nonzero fit.clock
    (fun _ lt => room D A P n y lt) σ

end
end OwfCommit.V19BootProofAllocation
