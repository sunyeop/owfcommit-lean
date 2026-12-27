import OwfCommit.Circuits.PrivateRegisters.RoundBase

/-!
# A monitored call with no reply

A disabled call still writes the event at its actual position in the
log. Summing over the old log labels accounts for non-injective updates.
All equalities are on arbitrary operators and include off-diagonal entries.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction InstrumentComposition Matrix
open GuessCircuitCost (Round)
open CircuitModel (Interface)
open AdaptiveVerifierQuery (Query)
open TranscriptBridge (Update watchStep monitor monitor_branch attach sector sector_sum sector_attach)
open AdaptiveVerifierProgram (History request)
open MatrixGuess (entries)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 2500

open private OwfCommit.ActiveVerifier.pure_branch from OwfCommit.Arguments.Verifiers.ActiveVerifier

variable {d e r t m : ℕ} {a b : Fin d × Fin r} {x y : Fin e × Fin t}
  {σ : JointOperator (d*m) r} {τ : JointOperator (e*m) t}
  {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]

theorem SameBlock.zero : SameBlock (m := m) a b x y 0 0 := by
  intro i j
  simp [sector]

theorem SameBlock.sum {ι : Type} [Fintype ι]
    {s : ι → JointOperator (d*m) r} {u : ι → JointOperator (e*m) t}
    (h : ∀ z, SameBlock a b x y (s z) (u z)) :
    SameBlock a b x y (∑ z, s z) (∑ z, u z) := by
  intro i j
  simp only [sector_sum,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun z _ => h z i j

theorem SameBlock.smul (same : SameBlock a b x y σ τ) (c : ℝ) :
    SameBlock a b x y (c • σ) (c • τ) := by
  intro i j
  have h := same i j
  simp only [sector,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply] at h ⊢
  rw [h]

theorem SameBlock.mix (μ : PMF Ω) (I : Ω → Instrument Ξ (d*m))
    (K : Ω → Instrument Ξ (e*m)) (z : Ξ)
    (h : ∀ o, SameBlock a b x y ((I o).branch z σ) ((K o).branch z τ)) :
    SameBlock a b x y ((InstrumentComposition.mix μ I).branch z σ)
      ((InstrumentComposition.mix μ K).branch z τ) := by
  rw [mix_branch,mix_branch]
  exact SameBlock.sum fun o => (h o).smul _

def update (f : Fin m → Fin m) (ρ : JointOperator (d*m) r) : JointOperator (d*m) r :=
  ∑ i : Fin m, attach (f i) (sector i i ρ)

theorem SameBlock.updated (same : SameBlock a b x y σ τ) (f : Fin m → Fin m) :
    SameBlock a b x y (update f σ) (update f τ) := by
  apply SameBlock.sum
  intro k i j
  rw [sector_attach,sector_attach]
  split
  · exact same _ _
  · rfl

theorem then_pure (f : Ω → Fin m → Fin m) (o : Ω)
    (K : Ω → Instrument Ξ (d*m)) (z : Ξ) (ρ : JointOperator (d*m) r) :
    (thenBranch (monitor f (sample (PMF.pure o) d)) K).branch z ρ =
      (K o).branch z (update (f o) ρ) := by
  rw [thenBranch_branch,Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
  · simp only [monitor_branch,OwfCommit.ActiveVerifier.pure_branch,ite_true,update]
  · intro q _ ne
    simp [monitor_branch,OwfCommit.ActiveVerifier.pure_branch,ne,attach]

namespace Stops

variable {A : Interface} (J : Round) (δ : Update m) (h : Stops A J.d)
include h

theorem exchange (H : History J.h) (i : Fin (entries J.h))
    (t : Transcript) (w : Message)
    (K : Option (↥((A.retime J.size).messages J.n)) → Instrument Ξ (J.d*m))
    (z : Ξ) (ρ : JointOperator (J.d*m) r) :
    (thenBranch ((watchStep δ i.val ((A.retime J.size).step J H i)).instrument t w) K).branch z ρ =
      (K none).branch z (update (δ (.exchange i.val w none)) ρ) := by
  let q := request J H (.reply i.val t w)
  have stop : (A.retime J.size).load J.n J.d q.encode = none := h q rfl
  have eq : (A.retime J.size).reply q = sample (PMF.pure none) J.d := by
    unfold Interface.reply
    rw [show (A.retime J.size).load q.round.n q.round.d q.encode = none from stop]
    rfl
  simp only [watchStep,Interface.step]
  rw [eq]
  exact then_pure _ _ _ _ _

theorem challenge (H : History J.h) (K : Option Bool → Instrument Ξ (J.d*m))
    (z : Ξ) (ρ : JointOperator (J.d*m) r) :
    (thenBranch (monitor (fun c => δ (.challenge c))
      ((A.retime J.size).challenge (request J H .challenge))) K).branch z ρ =
      (K none).branch z (update (δ (.challenge none)) ρ) := by
  let q := request J H .challenge
  have stop : (A.retime J.size).load q.round.n q.round.d q.encode = none := h q rfl
  rw [Interface.challenge,stop]
  exact then_pure _ _ _ _ _

theorem abort (H : History J.h) (ρ : JointOperator (J.d*m) r) :
    (monitor (fun _ => δ .abort) ((A.retime J.size).terminal (request J H .abort))).branch () ρ =
      update (δ .abort) ρ := by
  let q := request J H .abort
  have stop : (A.retime J.size).load q.round.n q.round.d q.encode = none := h q rfl
  rw [Interface.terminal,stop]
  simp only [monitor_branch,SequentialVerifier.identity_branch,update]

end Stops
end
end OwfCommit.PrivateDimension
