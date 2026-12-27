import OwfCommit.Arguments.Provers.AdaptiveFinish
import OwfCommit.Arguments.Provers.PathMean

/-! Run the remaining graph commitments inside a native opening
operation. All branches are fixed from the classical path and the fixed
initialization of that path; their Kraus maps are linear on any input. -/
namespace OwfCommit.NPGraphSuffix
open Matrix ProverInstruments GraphInteraction HamiltonianProtocol NPOpeningAttack NPAdaptiveFinish
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d z h : ℕ} {C : Type}

def after (I : Action C d) (known : State d) (next : Message → C → State d → Preparation d z) :
    Preparation d z :=
  afterInstrument I.instrument (fun a => (I.report a).map (fun (w,c) => next w c (I.posterior known a)))

theorem after_law (I : Action C d) (known : State d) (next : Message → C → State d → Preparation d z) :
    (after I known next).apply known.density =
      NPPathMean.mean (I.run known) (fun o => o.elim 0 (fun (w,c,σ) => (next w c σ).apply σ.density)) := by
  rw [after,afterInstrument_action_weighted]
  change _ = ∑' out, ((I.run known) out).toReal • _
  rw [Action.run,expectation_map]
  apply Finset.sum_congr rfl
  intro a _
  rcases h : I.report a with _ | ⟨w,c⟩ <;> simp [chosen,reject,Preparation.apply]

open private OwfCommit.InstrumentComposition.amplitude OwfCommit.InstrumentComposition.amplitude_sq from OwfCommit.Quantum.InstrumentComposition

def sample {X : Type} [Fintype X] (μ : PMF X) (next : X → Preparation d z) : Preparation d z :=
  afterInstrument (InstrumentComposition.sample μ d) (fun x => some (next x))

theorem sample_apply {X : Type} [Fintype X] (μ : PMF X) (next : X → Preparation d z) (ρ : Operator d) :
    (sample μ next).apply ρ = NPPathMean.mean μ (fun x => (next x).apply ρ) := by
  rw [sample,afterInstrument_apply,NPPathMean.mean,tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  have atom : SourceRootReadout.branchOperator (InstrumentComposition.sample μ d) x ρ = (μ x).toReal • ρ := by
    simp only [SourceRootReadout.branchOperator,InstrumentComposition.sample,Fintype.sum_unique,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,smul_smul,
      OwfCommit.InstrumentComposition.amplitude_sq _ ENNReal.toReal_nonneg]
    ext i j : 1
    exact Complex.real_smul.symm
  rw [atom]
  exact (applyLinear (next x)).map_smul_of_tower _ _

variable (V : Circuits C h d) (P : BitProtocol) (n j : ℕ)
local notation "B" => V.toProver
local notation "μmean" => NPPathMean.mean
abbrev Final (X : Type) (C : Type) (d z : ℕ) := X → C → State d → Preparation d z

def value {X : Type} (finish : Final X C d z) : Option (X × (C × State d)) → Operator z :=
  fun o => o.elim 0 (fun (x,c,σ) => (finish x c σ).apply σ.density)

def rounds (edge : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n)) (finish : Final Transcript C d z) :
    ℕ → Transcript → C → State d → Preparation d z
  | 0,t,c,σ => finish t c σ
  | k+1,t,c,σ => after (V.send j edge earlier t c) σ
      (fun w c' σ' => rounds edge earlier r finish k (t ++ [(w,P.reply n r t w)]) c' σ')

open private OwfCommit.ProverResponseLaw.action_finite OwfCommit.ProverResponseLaw.bitRounds_finite
  OwfCommit.ProverResponseLaw.commitEdges_finite from OwfCommit.Arguments.Graph.ProverResponseLaw

private theorem finiteSend (j : ℕ) (e : Edge h) (earlier : Commitments h) (t : Transcript) (s : C × State d) :
    ((B).send j e earlier t s).support.Finite := OwfCommit.ProverResponseLaw.action_finite _ _

theorem rounds_law (edge : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n))
    (finish : Final Transcript C d z) (k : ℕ) (t : Transcript) (c : C) (σ : State d) :
    (rounds V P n j edge earlier r finish k t c σ).apply σ.density =
      μmean ((B).bitRounds P n j edge earlier r k t (c,σ)) (value finish) := by
  induction k generalizing t c σ with
  | zero => rw [Prover.bitRounds,NPPathMean.pure]; rfl
  | succ k ih =>
    rw [rounds,after_law,Prover.bitRounds,NPPathMean.bind]
    · apply congrArg (μmean ((V.send j edge earlier t c).run σ))
      funext o
      rcases o with _ | ⟨w,c',σ'⟩
      · rw [NPPathMean.pure]; rfl
      · exact ih _ _ _
    · exact finiteSend V _ _ _ _ _
    · rintro (_ | ⟨w,c',σ'⟩) _
      · simp [PMF.support_pure]
      · exact OwfCommit.ProverResponseLaw.bitRounds_finite P n (B) (finiteSend V) _ _ _ _ _ _ _

def edges (finish : Final (Commitments h) C d z) : List (Edge h) → Commitments h → C → State d → Preparation d z
  | [],t,c,σ => finish t c σ
  | e::es,t,c,σ => sample (PMF.uniformOfFintype (Bits (P.receiverCoins n))) (fun r =>
      rounds V P n j e t r (fun u c' σ' => edges finish es (Function.update t e u) c' σ') (P.rounds n) [] c σ)

theorem edges_law (finish : Final (Commitments h) C d z) (es : List (Edge h)) (t : Commitments h) (c : C) (σ : State d) :
    (edges V P n j finish es t c σ).apply σ.density =
      μmean ((B).commitEdges P n j es t (c,σ)) (value finish) := by
  induction es generalizing t c σ with
  | nil => rw [Prover.commitEdges,NPPathMean.pure]; rfl
  | cons e es ih =>
    rw [edges,sample_apply,Prover.commitEdges,NPPathMean.bind]
    · apply congrArg (μmean (PMF.uniformOfFintype (Bits (P.receiverCoins n))))
      funext r
      rw [rounds_law,NPPathMean.bind]
      · apply congrArg (μmean ((B).bitRounds P n j e t r (P.rounds n) [] (c,σ)))
        funext o
        rcases o with _ | ⟨u,c',σ'⟩
        · rw [NPPathMean.pure]; rfl
        · exact ih _ _ _
      · exact OwfCommit.ProverResponseLaw.bitRounds_finite P n (B) (finiteSend V) _ _ _ _ _ _ _
      · rintro (_ | ⟨u,c',σ'⟩) _
        · simp [PMF.support_pure]
        · exact OwfCommit.ProverResponseLaw.commitEdges_finite P n (B) (finiteSend V) _ _ _ _
    · exact Set.toFinite _
    · intro r _
      exact (by
        rw [PMF.support_bind]
        apply (OwfCommit.ProverResponseLaw.bitRounds_finite P n (B) (finiteSend V) j e t r (P.rounds n) [] (c,σ)).biUnion
        rintro (_ | ⟨u,c',σ'⟩) _
        · simp [PMF.support_pure]
        · exact OwfCommit.ProverResponseLaw.commitEdges_finite P n (B) (finiteSend V) _ _ _ _)

end
end OwfCommit.NPGraphSuffix
