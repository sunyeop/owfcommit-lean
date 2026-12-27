import OwfCommit.Binding.GuessCircuitCost
import OwfCommit.Arguments.Permutations.PermutationGateWord

/-! The measured simulator driven by one flat register of independent bits. -/

namespace OwfCommit.SimulatorTapeRealization

open ClassicalInteraction HamiltonianProtocol Matrix PermutationTapeMachine VerifiedSimulation
open scoped ENNReal

open private OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle OwfCommit.VerifiedSimulation.Replies.fullFamily
  OwfCommit.VerifiedSimulation.Replies.cycleFamily from OwfCommit.Simulation.VerifiedSimulation

private theorem uniform_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype α).bind (fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext ⟨a,b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp only [ite_true, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
      rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
    · intro b' hb
      simp [Ne.symm hb]
  · intro a' ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]

/-- Batch sampling is the uniform law on the finite array of trial words. -/
theorem draw_from_array (h trials : ℕ) :
    (PMF.uniformOfFintype (Fin trials → Trial h)).map List.ofFn = draw h trials := by
  induction trials with
  | zero =>
    rw [draw, show (List.ofFn : (Fin 0 → Trial h) → _) = Function.const _ [] by rfl, PMF.map_const]
  | succ trials ih =>
    let e := Fin.consEquiv (fun _ : Fin (trials+1) => Trial h)
    rw [draw, ← PermutationDecoder.map_uniform e, ← uniform_prod, PMF.map_bind, PMF.map_bind]
    congr 1
    funext t
    rw [← ih, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext rest
    simp [e, Function.comp_def, List.ofFn_succ, Fin.consEquiv_apply]

/-- Split the contiguous work tape into consecutive fixed-width trial words. -/
def splitTape (h trials : ℕ) : Bits (trials * width h) ≃ (Fin trials → Trial h) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def decodeTape (h trials : ℕ) (wire : Bits (trials * width h)) : Relabeling h :=
  PermutationGateWord.runByGates h (List.ofFn (splitTape h trials wire))

theorem decodeTape_law (h trials : ℕ) :
    (PMF.uniformOfFintype (Bits (trials * width h))).map (decodeTape h trials) =
      PermutationDecoder.fromBits h trials := by
  calc
    _ = (((PMF.uniformOfFintype (Bits (trials * width h))).map (splitTape h trials)).map
        List.ofFn).map (run h) := by
      simp only [PMF.map_comp]
      congr 1
      funext wire
      exact PermutationGateWord.runByGates_correct _ _
    _ = _ := by rw [PermutationDecoder.map_uniform, draw_from_array, sampler_eq]

private theorem mix_map_branch {α β Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
    {d r : ℕ} (μ : PMF α) (f : α → β) (family : β → Instrument Ω d) (o : Ω)
    (ρ : JointOperator d r) :
    (InstrumentComposition.mix μ (family ∘ f)).branch o ρ =
      (InstrumentComposition.mix (μ.map f) family).branch o ρ := by
  classical
  simp only [InstrumentComposition.mix_branch, PMF.map_apply, tsum_fintype]
  rw [show (∑ b, (∑ a, if b = f a then μ a else 0).toReal • (family b).branch o ρ) =
      ∑ b, ∑ a, (if b = f a then (μ a).toReal else 0) • (family b).branch o ρ by
    apply Finset.sum_congr rfl
    intro b _
    rw [ENNReal.toReal_sum (fun a _ => by split <;> simp [μ.apply_ne_top]), Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_smul]

noncomputable section

variable {P : BitProtocol} {n h d : ℕ} {pre : HonestChallenge.Strategy P n h d 1}

private def conditional (A : Replies pre) (graph : Graph h) (guess : Bool)
    (π : Relabeling h) : Instrument Bool d :=
  if guess then OwfCommit.VerifiedSimulation.Replies.measuredCycle A (fun e => decide (e ∈ orderedCycle π))
    (orderedCycle π) else OwfCommit.VerifiedSimulation.Replies.measuredFull A graph π

/-- Independently sample the guess bit and the flat rank tape. Each branch
runs the same bounded rank decoder on its tape and the native wire operation
for the decoded permutation. -/
def instrument (A : Replies pre) (graph : Graph h) : Instrument Bool d :=
  InstrumentComposition.mix (PMF.uniformOfFintype Bool) fun guess =>
    InstrumentComposition.mix (PMF.uniformOfFintype (Bits (n * width h)))
      (conditional A graph guess ∘ decodeTape h n)

/-- Both outcomes of the real tape-driven experiment agree on every private
and reference input with the sampler instrument used by the rewind proof. -/
theorem branch (A : Replies pre) (graph : Graph h) (o : Bool) {r : ℕ} (ρ : JointOperator d r) :
    (instrument A graph).branch o ρ = (A.samplerInstrument graph).branch o ρ := by
  let taped (guess : Bool) := InstrumentComposition.mix (PMF.uniformOfFintype (Bits (n * width h)))
    (conditional A graph guess ∘ decodeTape h n)
  let model (guess : Bool) := if guess then OwfCommit.VerifiedSimulation.Replies.cycleFamily A
    (PermutationDecoder.fromBits h n) (fun π e => decide (e ∈ orderedCycle π)) orderedCycle else
      OwfCommit.VerifiedSimulation.Replies.fullFamily A graph (PermutationDecoder.fromBits h n)
  change (InstrumentComposition.mix (PMF.uniformOfFintype Bool) taped).branch o ρ =
    (InstrumentComposition.mix (PMF.uniformOfFintype Bool) model).branch o ρ
  rw [InstrumentComposition.mix_branch _ taped, InstrumentComposition.mix_branch _ model]
  apply Finset.sum_congr rfl
  intro guess _
  apply congrArg (((PMF.uniformOfFintype Bool) guess).toReal • ·)
  dsimp only [taped]
  rw [mix_map_branch, decodeTape_law]
  cases guess <;> simp only [model, OwfCommit.VerifiedSimulation.Replies.cycleFamily,
    OwfCommit.VerifiedSimulation.Replies.fullFamily, ite_true, ite_false, Bool.false_eq_true] <;> rfl

/-- A local private matrix-unit certificate against the tape instrument
supplies the backend's matched semantics for every reference dimension. -/
theorem matched_of_matrixUnits {A : NativePrograms} (V : A.Verifier) (J : GuessCircuitCost.Round)
    (L : GuessCircuitCost.Layout J.d) (F : RewindCircuit.Rect J.d (J.d*L.workspace))
    (same : ∀ i j,
      KrausEquality.privateAction (L.matchKraus F) (Matrix.single i j 1) =
      KrausEquality.privateAction
        ((instrument ((A.round V P J.n J.h J.graph J.d J.i).replies J.graph) J.graph).kraus true)
        (Matrix.single i j 1)) {r : ℕ} (ρ : JointOperator J.d r) :
    L.readMatch F (jointToOperator ρ) = jointToOperator ((J.instrument A P V).branch true ρ) := by
  rw [L.readMatch_eq_branch_of_matrixUnits F _ same, branch]
  rfl

end
end OwfCommit.SimulatorTapeRealization
