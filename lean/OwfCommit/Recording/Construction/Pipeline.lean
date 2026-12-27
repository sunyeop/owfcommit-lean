import OwfCommit.Recording.Construction.Start
import OwfCommit.Recording.Construction.Tag
import OwfCommit.Extraction.HonestSuffix.Coins

/-! Starting from the physical blank register, draw the native challenge seed, compute its label and execute the same checked readout. -/
namespace OwfCommit.RecorderConstructionPipeline

open ClassicalInteraction InteractiveHashing Matrix
open HeavyParentInstrument (Program)
open CHVIdealStrategy (Node branch normal switchAt branch_zero branch_succ)
open ResponseSamplerEmbed (route pull_route pull_constant)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_bind bounded_map bounded_constant)
open ResponseSamplerLink (Relation Live)
open MeasuredProgramPlan (Plan Bounded eval)
open EffectBound (pull pull_continueWith)
open scoped Classical
open PublicHashKey OperationalPooledCHV CHVPrefixExecution
open RecorderConstructionDraw (Mixtures Fair)
open ResponseSamplerLink (Final)
open CHVSourceInput (selectedProgram RowData)
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open RecorderConstructionPrefix
open InverterInstrument (terminal atTag challengeAt challenge)
open EffectBound (indicator labels_score)
open CHVJointOracle (labels)
open ResponseSamplerMass (Starts)
open MeasuredProgramEvents (score)
open InverterTapeTheorem (accepts success)
open RecorderConstructionStart (program agreement)
open InverterInstrument (singleton_law challenge_law)
open HonestSuffixCoins (draw)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
set_option maxHeartbeats 1500000
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal₀ : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal₀ sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))


local notation "ctx" => PMF.pure (0 : Fin 1)
local notation "S₀" => Schedule (normal := normal₀) c j ctx
local notation "C₀" => X.recorder.circuit
abbrev seed := (S₀).seedWidth (0 : Fin 1)

def tag (y : Bits (d n)) (z : Bits (seed (normal₀ := normal₀) c j)) : (S₀).Context :=
  ⟨(0 : Fin 1),z,(S₀).label (0 : Fin 1) z y⟩

variable {p k t : ℕ}

abbrev Body (n w p k : ℕ) := Bits w → Plan (Option (Bits n)) (2^p) k

def seeded {w : ℕ} (Q : Body n w p k) := bind (draw p k w) 1 Q

theorem bounded {w : ℕ} {Q : Body n w p k} (fit : w ≤ k)
    (bound : ∀ z, Bounded (Q z) t) : Bounded (seeded Q) (1+t) :=
  bounded_bind _ _ _ (HonestSuffixCoins.bounded p k w fit) bound

variable {R : Relation X.recorder.circuit.memory (2^p)}
    (K : Queries X c j (PMF.pure (0 : Fin 1))) (y : Bits (d n))
    {Q : Body n (seed (normal₀ := normal₀) c j) p k}

local notation "w₀" => seed (normal₀ := normal₀) c j

theorem final (mix : Mixtures R) (fit : w₀ ≤ k)
    (ok : ∀ z, Final R (Q z) t (atTag X c j ctx K (tag (normal₀ := normal₀) c j y z))) :
    Final R (seeded Q) (1+t) (challengeAt X c j ctx K 0 y) := by
  have coins : Fair (draw p k w₀) := HonestSuffixCoins.law p k _ fit
  exact (coins.draw mix).final (Q := Q) ok

theorem success_eq {s : ℕ} {init : Plan Unit (2^p) k}
    (start : Starts R (C₀).initial init s)
    (mix : Mixtures R) (fit : w₀ ≤ k)
    (ok : ∀ z, Final R (Q z) t (atTag X c j ctx K (tag (normal₀ := normal₀) c j y z))) :
    success (f n) y (labels (challenge X c j ctx K y) (C₀).initial) =
      score (fun _ : Bits 0 => program init s (seeded Q)) (s+(1+t)) (accepts (f n) y) := by
  rw [challenge_law,← singleton_law X c j K y]
  exact agreement start (final X c j K y mix fit ok) (f n) y

end

end OwfCommit.RecorderConstructionPipeline
