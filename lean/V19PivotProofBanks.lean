import V19PivotProofBanksInstalled
import V19PivotProofBanksPlan
import V19PivotProof
import V19EmitProofFamily
import V19EndProofDilation

/-! For the finite family, both retained banks can be left untouched
during a row. The only preparation required is the original sender's. -/
namespace OwfCommit.V19PivotProofBanks

open ClassicalInteraction V19PublicKey
open V19CHVWireOracle (selectedOffset Coordinate)
open V19PropagateProof (precision precision_pos)
open V19CHVPrefixExecution (Pick)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family
open private OwfCommit.V19PublicModel.Protocol from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : V19UniformSender.Program) (sign : Bool) (k a t n : ℕ)
  (h : (V19Grid.schedule I.wire f).normal n = true)

local notation "P₀" => OwfCommit.V19PublicModel.Protocol I f
local notation "J" => V19UniformSender.interpreter
local notation "N" => V19EndProofDilation.native I f
local notation "S" => V19InverterTapeTheorem.family J N ideal u sign k a
local notation "G" => (S).sender n h
local notation "A" => (G).circuit
local notation "b" => (S).measured.width n
local notation "cfg" => (V19CHVIdealBound.calibration ideal).cfg
local notation "r" => precision (V19SourceExtraction.pivots n (d n)) n t

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))

theorem sender : A = (J).circuit P₀ u n := by
  unfold V19InverterTapeTheorem.family
  rfl

/-- This alias specializes the indexed theorem before introducing the
chosen position and the dependent recorder control. -/
abbrev pull_expand :=
  V19PivotProofBanksInstalled.pull_expand G b c j cfg r (precision_pos _ _ _)

/-- Transport for arbitrary memory padding and any reachable bank stage. -/
abbrev transfer :=
  V19PivotProofBanksInstalled.transfer G b c j cfg r (precision_pos _ _ _)

def prepare {v : ℕ} {g : (V19Grid.schedule I.wire f).normal v = true}
    {s : Bool} {l : ℕ} (U : V19RootScheduledSetup.Parameters I f v g s l) (m : ℕ)
    (i : Fin ((V19Grid.schedule I.wire f).componentsPred v+1))
    (o : Fin ((V19Grid.schedule I.wire f).repetitionsPred v+1))
    (p : Pick (((U.setup m).input m).native)) (pos w : ℕ)
    (q : Coordinate ((J).circuit P₀ u v))
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : V19IndexedWireHash.Code I) (W : V19FairTapeMachine.WidthCode d) :=
  V19PivotProof.prep hf C W P₀ u
    ⟨v,selectedOffset (((U.setup m).input m).native) i o p,pos,w,q.1,q.2⟩

abbrev prep := prepare u G b c j

end
end OwfCommit.V19PivotProofBanks
