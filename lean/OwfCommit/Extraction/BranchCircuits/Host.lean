import OwfCommit.Extraction.BranchCircuits.Engine
import OwfCommit.Extraction.BranchCircuits.Transfer
import OwfCommit.Extraction.BranchCircuits.Banks
import OwfCommit.Recording.Controller.Padded

/-! Instantiate the campaign engine on the sender of the registered
two-bank measurement. Only the bare sender has to be implemented. -/
namespace OwfCommit.BranchCircuitHost

open ClassicalInteraction
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program width memory interpreter)
open HonestSuffixCode (Point point payload)
open RecorderControllerConcrete (parameters)
open RecorderControllerSetup (installed rel)
open RecorderControllerNative (slice)
open RecorderControllerPadded (embed)
open BranchCircuitBanks (related)
open BranchCircuitNative (fields body charge limit Enough)
open RecorderConstructionQuery (Engine ticks query)
open RecorderConstructionNode (History)
open CHVWireOracle (selectedOffset)
open CHVPrefixExecution (Pick Coord)
open ResponseSamplerLink (Live)
open MeasuredProgramPlan (Plan Bounded)
open RowSynthesisRows (rows coin)
open EffectBound (runQueries)
open BranchCircuitTransfer (codeLength)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a b : ℕ)

local notation "G" => parameters I f n h sign a P A
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G).setup b).input b).native
local notation "m₀" => TreeSourceExtraction.pivots n (d n)
local notation "w₀" => ThresholdParameters.output n 0
local notation "len₀" => TreeSourceExtraction.labelWidth n (d n)
local notation "rule₀" => (ExchangeGrammar.rule I.wire f).valid n
local notation "D₀" => memory A n


theorem suffix (stage k off m w pos : ℕ) (q : Point) (fit : A.gates.fuel n ≤ k)
    (cap : w+m ≤ k) :
    Live (related G b stage) (related G b stage) id
      (HonestSuffix.honest A n k rule₀ off m w pos q) (m*3)
      (CHVWireOracle.honest (Q).circuit rule₀ off m w pos q) := by
  have Z := BranchCircuitBanks.zero G b stage
  exact HonestSuffix.live A n k rule₀ off (C := (Q).circuit)
    (R := related G b stage) id Z (fun _ => BranchCircuitBanks.mix G b stage (PMF.uniformOfFintype _))
    (fun j t u => BranchCircuitBanks.send G b stage LinearMap.id j t u _
      (SenderCircuitLaw.live P A n k fit j t u)) m w pos q cap

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
    (cfg : CHVDiscreteCut.Parameters) (r k : ℕ) (cut : Fin (TreeSourceExtraction.pivots n (d n)+1))

local notation "prob" => coin cfg h
local notation "off" => selectedOffset X c j
local notation "raw" => BranchCircuitNative.query hf C W P A n k
local notation "time" => BranchCircuitNative.ticks m₀ cut.val

def engine : Engine X cut D₀ k where
  coin := HonestSuffixCoins.draw (width A n) k (Nat.clog 2 (cut.val+1))
  body p := body hf C W P A n k (off p) prob r
  step := 1
  last p := HonestSuffix.honest A n k rule₀ (off p) (m₀-cut.val) w₀ cut.val
  finalTime := (m₀-cut.val)*3

local notation "E" => engine hf C W P A n h sign a b c j cfg r k cut

theorem clock : ticks E = time := rfl

theorem same (p : Pick X) (q : Point) (y : Bits len₀) :
    query E p q y = raw (off p) prob r m₀ w₀ cut q y := by
  have eq : RecorderConstructionTail.suffix X cut ((E).last p) =
      BranchCircuitAttach.suffix (w := w₀) cut
        (HonestSuffix.honest A n k rule₀ (off p) (m₀-cut.val) w₀ cut.val) := by
    funext o
    rcases o with _|⟨t,u⟩ <;> rfl
  rw [query,eq]
  rfl

end
end OwfCommit.BranchCircuitHost
