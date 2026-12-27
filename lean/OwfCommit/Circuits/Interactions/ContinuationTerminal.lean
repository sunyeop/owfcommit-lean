import OwfCommit.Circuits.Interactions.ContinuationVerifier

/-!
# Failed calls and terminal calls

A failed call has one outcome, with identity Kraus operator and abort
report. On a successful terminal call, discarding the environment is
exactly the sum over all measured outcomes, also on a reference system.
-/
namespace OwfCommit.CircuitContinuation

open ClassicalInteraction InstrumentComposition Matrix ProverInstruments
open CircuitModel (Interface Port)
open AdaptiveVerifierQuery
open AdaptiveVerifierProgram (challengeBit)
open MeasuredGateError (kraus)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 2300

open private OwfCommit.ActiveVerifier.pure_branch from OwfCommit.Arguments.Verifiers.ActiveVerifier

variable {d r : ℕ} {Ω : Type} [Fintype Ω]

private theorem idle_kraus (d : ℕ) :
    kraus d 1 (Port.idle d).columns 0 = 1 := by
  have col : (Port.idle d).columns = ProverResponseLaw.insert (Port.idle d).zero := by
    unfold Port.columns
    rw [show (Port.idle d).unitary.val = 1 from rfl,Matrix.one_mul]
  rw [col]
  ext i j : 1
  rw [kraus, Matrix.mul_apply]
  change (∑ k : Fin (d*1), (if k = finProdFinEquiv (i,(0 : Fin 1)) then 1 else 0) *
    (if k = finProdFinEquiv (j,(0 : Fin 1)) then 1 else 0 : ℂ)) = (1 : Operator d) i j
  simp [Matrix.one_apply,eq_comm]

theorem idle_branch (ρ : JointOperator d r) :
    (idle d).instrument.branch (0 : Fin 1) ρ = ρ := by
  have unit : extendReference d r (1 : Operator d) = 1 := Matrix.one_kronecker_one
  unfold idle
  rw [Port.measured_branch]
  change let K := extendReference d r (kraus d 1 (Port.idle d).columns 0)
         K * ρ * Kᴴ = ρ
  rw [idle_kraus,unit]
  simp

theorem idle_follow (K : After d r) (ρ : JointOperator d r) : follow (idle d) K ρ = K none ρ := by
  change (∑ i : Fin 1, K none ((idle d).instrument.branch i ρ)) = _
  rw [Fintype.sum_unique]
  change K none ((idle d).instrument.branch (0 : Fin 1) ρ) = _
  rw [idle_branch]

theorem success (I : Interface) (q : Query) (W : Port q.round.d)
    (load : (I.retime q.round.size).load q.round.n q.round.d q.encode = some W) :
    I.act q.round.size q.round.d q.encode = (I.retime q.round.size).measure q W := by
  change I.load q.round.size q.round.d q.encode = some W at load
  rw [Interface.act,Interface.select,load]
  rfl

theorem read_branch [DecidableEq Ω] (S : Action Message d) (f : Report → Ω)
    (z : Ω) (ρ : JointOperator d r) :
    (Interface.post S (f ∘ S.report)).branch z ρ =
      follow S (fun a σ => if z = f a then σ else 0) ρ := by
  simp only [follow,Interface.post,thenBranch_branch,OwfCommit.ActiveVerifier.pure_branch,
    Function.comp_apply]

theorem discard_branch (W : Port d) (label : Fin (2^W.env) → Report) (ρ : JointOperator d r) :
    follow (W.measure label) (fun _ σ => σ) ρ =
      ∑ i, let K := extendReference d r (W.discard.kraus i)
           K * ρ * Kᴴ := by
  unfold follow
  apply Finset.sum_congr rfl
  intro i _
  exact W.measured_branch label ρ i

namespace Matches
variable {V : Verifier} {I : Interface} (H : Matches V I)
include H

theorem challenge (q : Query) (z : Option Bool) (ρ : JointOperator q.round.d r) :
    (V.challenge q).branch z ρ = ((I.retime q.round.size).challenge q).branch z ρ := by
  rw [Verifier.challenge,read_branch,H q _ (fun _ => by simp)]
  unfold Interface.challenge
  cases e : (I.retime q.round.size).load q.round.n q.round.d q.encode with
  | none =>
    rw [idle_eq I _ _ _ e,idle_follow,OwfCommit.ActiveVerifier.pure_branch]
    rfl
  | some W =>
    rw [success I q W e,read_branch]

theorem terminal (q : Query) (ρ : JointOperator q.round.d r) :
    (V.terminal q).branch () ρ = ((I.retime q.round.size).terminal q).branch () ρ := by
  have plain : (V.terminal q).branch () ρ = follow (V.act q) (fun _ σ => σ) ρ := by
    simpa only [ite_true,Verifier.terminal,Function.comp_def] using read_branch (V.act q) (fun _ => ()) () ρ
  rw [plain,H q _ (fun _ => rfl)]
  unfold Interface.terminal
  cases e : (I.retime q.round.size).load q.round.n q.round.d q.encode with
  | none =>
    rw [idle_eq I _ _ _ e,idle_follow,SequentialVerifier.identity_branch]
  | some W =>
    rw [success I q W e]
    exact discard_branch W _ ρ

end Matches
end
end OwfCommit.CircuitContinuation
