import OwfCommit.Circuits.PrivateRegisters.SourceBase
import OwfCommit.Circuits.PrivateRegisters.Graph
import OwfCommit.Circuits.PrivateRegisters.SilentExact
import OwfCommit.Circuits.PrivateRegisters.BypassMarginal
import OwfCommit.Circuits.PrivateRegisters.OutputMarginal

/-!
# A complete log for a disabled verifier

Although no physical call accepts the private dimension, the honest
sender can still generate observable events. Run the fixed silent
verifier at private dimension one. The original private state, including
all its correlations, can be passed untouched around this experiment.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction RelationExecution ClassicalInteraction
open TranscriptCircuit (Subject)
open FrontierCircuit (Device)
open TranscriptBridge (Update attach sourceReal sourceViews source_real lifted)
open OutputChannel

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000
set_option maxRecDepth 3200

variable {K : ReductionModel} {R : Relation}
  (D : WitnessPreservingReduction K R) (A : Subject) (P : BitProtocol)
  (n : ℕ) (X : TrueSample R)
  (bad : 2^Nat.clog 2 X.privateDim ≠ X.privateDim) {m : ℕ}
  (δ : Update m) (a : Fin m)

include bad

theorem source :
    sourceReal D A.system A.verifier P n X δ a =
      back (d := X.privateDim) (r := X.referenceDim)
        (sourceReal D inactiveVerifier.system inactiveVerifier.verifier P n (sample X) δ a) := by
  rw [source_target D A,source_target D inactiveVerifier]
  let Y := lifted D Device.programs A.target n X
  let Z := lifted D Device.programs inactiveVerifier.target n (sample X)
  apply Tagged.returned_back
  intro i j u v t
  exact repeated A.target inactiveVerifier.target P n Y.vertices Y.graph Y.witness
    Y.privateDim Z.privateDim (unsupported A X.statement bad) (inactiveVerifier_stops _)
    δ (tagged_input D (.device A.target) n X (.device inactiveVerifier.target) a i j u v t)

theorem source_joint :
    (sourceViews D A.system A.verifier P n X δ a).state false =
      (reindexChannel X.privateDim m X.referenceDim).apply
        ((sourceViews D inactiveVerifier.system inactiveVerifier.verifier P n (sample X) δ a).state false) := by
  rw [source_real,source_real,source D A P n X bad δ a]
  exact (reindex_apply _).symm

theorem common (B : Subject) :
    sourceReal D A.system A.verifier P n X δ a = sourceReal D B.system B.verifier P n X δ a :=
  (source D A P n X bad δ a).trans (source D B P n X bad δ a).symm

end
end OwfCommit.PrivateDimension
