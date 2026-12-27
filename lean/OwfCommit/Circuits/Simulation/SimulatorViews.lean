import OwfCommit.Circuits.Simulation.SimulatorGraph
import OwfCommit.Circuits.Simulation.SimulatorSource

/-!
# Source execution and the exact distance of its padded views

For each true sample, both outputs are compared on the full qubit space
together with the unchanged reference. The real output uses the canonical
basis inclusion. The simulated output is obtained by running the circuits.
-/
namespace OwfCommit.CircuitSimulator

open ArgumentReduction ClassicalInteraction Matrix OutputChannel RelationExecution RewindCircuit
open CircuitSimulatorTrace (wires pad embed Realizes)
open CircuitSimulatorSource (present tagged)
open scoped ComplexOrder Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.CompiledViews.flatten_conjugate from OwfCommit.Simulation.CompiledViews

section Isometry

variable {d e r : ℕ} (E : Rect d e) (gram : Eᴴ * E = 1)

def isometry (E : Rect d e) (gram : Eᴴ * E = 1) : Channel d e where
  rank := 1
  kraus _ := E
  complete := by simp [gram]

theorem isometry_apply (ρ : Operator d) :
    (isometry E gram).apply ρ = E * ρ * Eᴴ := by
  simp [Channel.apply,isometry]

include gram in
private theorem remainder : (1 - E * Eᴴ).PosSemidef := by
  have p : (1-E*Eᴴ)ᴴ * (1-E*Eᴴ) = 1-E*Eᴴ := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ,gram,Matrix.one_mul,sub_self,sub_zero]
  exact p ▸ Matrix.posSemidef_conjTranspose_mul_self _

theorem isometry_distance (v : ReceiverViews) {e : ℕ} (J : Rect v.dim e) (h : Jᴴ * J = 1) :
    (Channel.mapViews v (isometry J h)).traceDistance = v.traceDistance := by
  refine le_antisymm (Channel.traceDistance_mapViews_le _ _) (TestsThrough.distance_le ?_)
  intro T pos comp
  refine ⟨J * T * Jᴴ,pos.mul_mul_conjTranspose_same _,?_,?_⟩
  · have eq : 1-J*T*Jᴴ = 1-J*Jᴴ + J*(1-T)*Jᴴ := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
      abel
    rw [eq]
    exact (remainder J h).add (comp.mul_mul_conjTranspose_same _)
  · intro b
    change _ = (J*T*Jᴴ * (isometry J h).apply (v.state b)).trace.re
    have pull : (isometry J h).pullback (J*T*Jᴴ) = T := by
      change (∑ _ : Fin 1, Jᴴ * (J*T*Jᴴ) * J) = T
      rw [Fintype.sum_unique,← Matrix.mul_assoc,← Matrix.mul_assoc,h,
        Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]
    rw [Channel.trace_dual,pull]

theorem extended_gram (r : ℕ) (d : ℕ) :
    (extend r (pad d))ᴴ * extend r (pad d) = 1 := by
  rw [← extend_adjoint,← extend_mul,CircuitSimulatorTrace.pad_gram,extend_one]

def padding (d r : ℕ) := isometry (extend r (pad d)) (extended_gram r d)

theorem padding_apply (ρ : JointOperator d r) :
    (padding d r).apply (jointToOperator ρ) = jointToOperator (embed ρ) := by
  rw [padding,isometry_apply]
  exact (OwfCommit.CompiledViews.flatten_conjugate (pad d) ρ).symm

theorem trace_embed (ρ : JointOperator d r) : (embed ρ).trace = ρ.trace := by
  have h := (padding d r).trace_apply (jointToOperator ρ)
  rwa [padding_apply,trace_jointToOperator,trace_jointToOperator] at h

theorem embed_pos {ρ : JointOperator d r} (h : ρ.PosSemidef) : (embed ρ).PosSemidef :=
  h.mul_mul_conjTranspose_same _

end Isometry

variable {K R} (D : WitnessPreservingReduction K R)

/-- Public reduction, statement preparation, all simulated rounds, and
tracing out that statement register. -/
def Algorithm.source (B : Algorithm) (D : WitnessPreservingReduction K R)
    (n : ℕ) (x : Message) (d : ℕ) : Instrument Unit (2^wires d) :=
  present x d (B.graph n (D.target n x).vertices (D.target n x).graph (tagged x d))

variable (W : RelationViewModel) (P : BitProtocol) (V : W.Verifier)
  (B : Algorithm) (n : ℕ) (X : TrueSample R)

def views : ReceiverViews where
  dim := 2^wires X.privateDim * X.referenceDim
  state b := if b then
      jointToOperator ((B.source D n X.statement X.privateDim).branch () (embed X.initial))
    else jointToOperator (embed ((W.real V P n X.statement X.witness X.privateDim).branch () X.initial))
  positive b := by
    cases b
    · exact jointToOperator_pos (embed_pos (Instrument.branch_pos _ _ X.positive))
    · exact jointToOperator_pos (Instrument.branch_pos _ _ (embed_pos X.positive))
  normalized b := by
    cases b
    · simp only [Bool.false_eq_true,ite_false,trace_jointToOperator,trace_embed]
      simpa only [Fintype.sum_unique,X.normalized] using
        (W.real V P n X.statement X.witness X.privateDim).sum_branch_trace X.initial
    · simp only [ite_true,trace_jointToOperator]
      simpa only [Fintype.sum_unique,trace_embed,X.normalized] using
        (B.source D n X.statement X.privateDim).sum_branch_trace (embed X.initial)

theorem views_eq (S : W.Simulator)
    (h : Realizes (B.source D n X.statement X.privateDim)
      (W.simulated S P n X.statement X.privateDim)) :
    views D W P V B n X =
      Channel.mapViews (W.views P V S n X) (padding X.privateDim X.referenceDim) := by
  unfold views Channel.mapViews
  congr 1
  funext b
  cases b
  · exact (padding_apply _).symm
  · exact (congrArg jointToOperator (h X.initial)).trans (padding_apply _).symm

theorem distance_eq (S : W.Simulator)
    (h : Realizes (B.source D n X.statement X.privateDim)
      (W.simulated S P n X.statement X.privateDim)) :
    (views D W P V B n X).traceDistance = (W.views P V S n X).traceDistance := by
  rw [views_eq D W P V B n X S h]
  exact isometry_distance _ _ _

end
end OwfCommit.CircuitSimulator
