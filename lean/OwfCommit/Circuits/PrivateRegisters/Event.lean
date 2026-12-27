import OwfCommit.Circuits.PrivateRegisters.Secure

/-!
# Recovering the event-wise joint state and the verifier's marginal

The simulator and recorder need only their own generated code. The
separating table in the proof never becomes part of that code.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction RelationExecution ClassicalInteraction OutputChannel
open TranscriptCircuit (Subject)
open TranscriptBuffer (relabel_apply)
open TranscriptBridge (Event Update feed sector attach logFor fullViews fullReal
  sourceReal source_real forget forget_discard)
open CompiledViews (withReference)
open scoped Classical ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000
set_option maxRecDepth 3300

variable {d r : ℕ}

def joint (σ : Operator (d*r)) : JointOperator d r :=
  σ.submatrix finProdFinEquiv finProdFinEquiv

theorem flatten (σ : Operator (d*r)) : jointToOperator (joint (d := d) (r := r) σ) = σ := by
  ext i j : 1
  simp only [joint,jointToOperator,Matrix.submatrix_apply,Equiv.apply_symm_apply]

private theorem inject : Function.Injective (@jointToOperator d r) := by
  have left (ρ : JointOperator d r) : joint (jointToOperator ρ) = ρ := by
    ext i j : 1
    simp only [joint,jointToOperator,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  exact Function.LeftInverse.injective left

namespace Accurate

variable {K R} {D : WitnessPreservingReduction K R} {P : BitProtocol}
  {A : Subject} {n : ℕ} {X : TrueSample R} {O : Plan X.privateDim}
  {v : Pair ((X.privateDim*O.size)*X.referenceDim)}
  {ε : ℝ≥0∞} (h : Accurate D A P n X O v ε)

local notation "L₀" => logFor A.system A.verifier P n D X
local notation "τ₀" => joint (d := X.privateDim*O.size) (r := X.referenceDim) (v.state false)
local notation "σ₀" => fullReal A.system A.verifier P n D X

include h

theorem replay {k} (δ : Update k) (a : Fin k) :
    sourceReal D A.system A.verifier P n X δ a =
      ∑ c : Fin O.size, attach (feed δ a (O.read c)) (sector c c τ₀) := by
  have u := (h.online δ a).symm
  rw [source_real,← flatten (d := X.privateDim*O.size) (r := X.referenceDim) (v.state false),
    relabel_apply] at u
  exact inject u

theorem label {k} (g : List Event → Fin k) (a : Fin k) :
    (∑ c with g (O.read c) = a, sector c c τ₀) =
      ∑ j with g ((L₀).decode j) = a, sector j j σ₀ :=
  TranscriptCircuit.Replay.label_sector D A.system A.verifier P n X O.size O.read τ₀ h.replay g a

theorem event (es : List Event) :
    (∑ c with O.read c = es, sector c c τ₀) =
      ∑ j with (L₀).decode j = es, sector j j σ₀ :=
  TranscriptCircuit.Replay.event_sector D A.system A.verifier P n X O.size O.read τ₀ h.replay es

theorem marginal :
    (withReference (OutputChannel.discard X.privateDim O.size) X.referenceDim).apply (v.state false) =
      (withReference (OutputChannel.discard X.privateDim (L₀).width) X.referenceDim).apply
        ((fullViews A.system A.verifier P n D X).state false) := by
  have e : forget τ₀ = forget σ₀ := by
    simpa [forget] using h.label (fun _ => (0 : Fin 1)) 0
  rw [TranscriptBridge.full_real,← flatten (d := X.privateDim*O.size) (r := X.referenceDim)
    (v.state false),← forget_discard,← forget_discard,e]

end Accurate
end
end OwfCommit.PrivateDimension
