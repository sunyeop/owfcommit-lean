import V19VerifierScope
import V19MeasuredSimulator

/-! The inflated verifier admits a physical dilation with a single work bit.
Its abort view preserves private memory, and the successful guess is fair. -/
namespace OwfCommit.V19VerifierScopeWitness

open Matrix ClassicalInteraction SimulatorCost GuessCircuitCost VerifiedSimulation
open HamiltonianProtocol InstrumentComposition MatrixSessionHybrid RewindCircuit
open V19VerifierScope V19FiniteGateSet
open scoped Classical ComplexOrder BigOperators ENNReal Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.V19VerifierScope.logic OwfCommit.V19VerifierScope.abort from V19VerifierScope
open private OwfCommit.TranscriptInstrument.tree OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.taped from TranscriptInstrument
open private OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredFull OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.fullFamily OwfCommit.VerifiedSimulation.Replies.cycleFamily from VerifiedSimulation
open private OwfCommit.InstrumentComposition.sum_probability from InstrumentComposition

private theorem abort_branch {d r : ℕ} (o : Option Bool) (ρ : JointOperator d r) :
    (OwfCommit.V19VerifierScope.abort d).branch o ρ = if o.isNone then ρ else 0 := by
  have id : extendReference d r (1 : Operator d) = 1 := Matrix.one_kronecker_one
  cases o <;> simp [OwfCommit.V19VerifierScope.abort, Instrument.branch, id]

private theorem mix_constant {X Y : Type} [Fintype X] [Fintype Y] {d r : ℕ} (μ : PMF X)
    (I : X → Instrument Y d) (b : Y) (ρ σ : JointOperator d r)
    (known : ∀ x, (I x).branch b ρ = σ) : (mix μ I).branch b ρ = σ := by
  rw [mix_branch]
  simp only [known]
  rw [← Finset.sum_smul, OwfCommit.InstrumentComposition.sum_probability, one_smul]

private theorem reply_branch (k n h d : ℕ) (G : Graph h) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : MatrixGuess.CycleTapes protocol n C)
    (hist : (OwfCommit.V19VerifierScope.logic k protocol n h d).pre.Context) {r : ℕ}
    (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredReply ((OwfCommit.V19VerifierScope.logic k protocol n h d).replies G)
      guess C tapes hist).branch true ρ = if guess.isSome then ρ else 0 := by
  cases hh : hist.2 <;> cases guess <;>
    simp [OwfCommit.VerifiedSimulation.Replies.measuredReply, hh, thenBranch_branch, Fintype.sum_option,
      WireLogic.replies, OwfCommit.V19VerifierScope.logic, abort_branch, mark_branch, paddedIdentity_branch]

private theorem zero_tree_branch {n m d r : ℕ} {Hist : Type} (D : Plan protocol n m d 1 Hist)
    (bits : Fin m → Bool) (indices : List (Fin m)) (hist : Hist) (finish : Hist → Instrument Bool d)
    (ρ σ : JointOperator d r) (known : ∀ hist, (finish hist).branch true ρ = σ) :
    (TranscriptInstrument.compile D bits indices hist finish).branch true ρ = σ := by
  unfold TranscriptInstrument.compile
  induction indices generalizing hist with
  | nil => exact known hist
  | cons i rest ih =>
    rw [OwfCommit.TranscriptInstrument.tree]
    unfold OwfCommit.TranscriptInstrument.session
    split
    · exact ih _
    · let K := OwfCommit.TranscriptInstrument.tree D.step D.advance D.retained bits rest (D.advance i hist ()) finish
      change (mix (PMF.uniformOfFintype (Bits (protocol.senderCoins n))) (fun _ => K)).branch true ρ = σ
      exact mix_constant _ _ _ _ _ (fun _ => ih _)

private theorem trial_branch (k n h d : ℕ) (G : Graph h) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : MatrixGuess.CycleTapes protocol n C) (input : Graph h) {r : ℕ}
    (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial ((OwfCommit.V19VerifierScope.logic k protocol n h d).replies G)
      guess C tapes input).branch true ρ = if guess.isSome then ρ else 0 := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial
  exact zero_tree_branch _ _ _ _ _ _ _ (fun hist => reply_branch k n h d G guess C tapes hist ρ)

theorem native_match (extra : ℕ → ℕ) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    ((native extra).matchedInstrument () protocol J.n J.h J.graph J.d J.i).branch true ρ = (1/2 : ℝ) • ρ := by
  let R := (OwfCommit.V19VerifierScope.logic (extra J.n) protocol J.n J.h J.d).replies J.graph
  let μ := PermutationDecoder.fromBits J.h J.n
  let F := OwfCommit.VerifiedSimulation.Replies.fullFamily R J.graph μ
  let C := OwfCommit.VerifiedSimulation.Replies.cycleFamily R μ
    (fun π e => decide (e ∈ orderedCycle π)) orderedCycle
  have hF : F.branch true ρ = ρ := by
    exact mix_constant μ _ true ρ ρ fun π => mix_constant _ _ true ρ ρ fun tapes => trial_branch ..
  have hC : C.branch true ρ = 0 := by
    exact mix_constant μ _ true ρ 0 fun π => mix_constant _ _ true ρ 0 fun tapes => trial_branch ..
  change (mix (PMF.uniformOfFintype Bool) (fun g => if g then C else F)).branch true ρ = _
  rw [mix_branch, Fintype.sum_bool]
  simp [hF, hC, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, one_div]

section Physical

open private OwfCommit.V19PhysicalGateSupport.mul_inclusion OwfCommit.V19PhysicalGateSupport.adjoint_mul
  from V19PhysicalGateSupport
open private OwfCommit.InstrumentDilation.discard_slice from InstrumentDilation
open private OwfCommit.RewindCircuit.zeroEmbedding from RewindCircuit
open private OwfCommit.V19FiniteGateSet.scale_square from V19FiniteGateSet
open private OwfCommit.KrausEquality.action_tensor from KrausEquality

local notation "Coor" => V19CanonicalFlagCoordinates

private def wire (d : ℕ) : Fin (Nat.clog 2 d + 1 + 2) := V19CanonicalFlagCoordinates.workBit (Nat.clog 2 d) 1 0

/-- One Hadamard generates the successful guess flag on a blank workspace.
The two extra layout wires remain untouched. -/
def physical (d : ℕ) : V19PhysicalWorkspace.Program d :=
  ⟨1, by decide, [stepOf (.h (wire d))]⟩

theorem preserves (d : ℕ) : (physical d).Preserves := by
  apply (physical d).checked
  have low : ∀ i, V19PhysicalGateSupport.target (Local.h (wire d)) = some i →
      Nat.clog 2 d + 1 + 2 - i.val ≤ 1 := by
    intro i hi
    have eq : wire d = i := Option.some.inj hi
    subst i
    change Nat.clog 2 d + 1 + 2 - (Nat.clog 2 d+2+0) ≤ 1
    omega
  have h := V19PhysicalGateSupport.blockCheck_low (d := d) (t := 1) (Local.h (wire d)) low
  change V19PhysicalGateSupport.blockCheck (d*2^1) (Local.h (wire d)) && true = true
  rw [h]
  rfl

private abbrev viewBits {d : ℕ} (a : Fin d) (u : Fin 2) : Bits (Nat.clog 2 d + 1 + 2) :=
  (basis _).symm (Fin.castLEEmb (physical d).capacity (finProdFinEquiv (a,u)))

private theorem spectators {d : ℕ} (a b : Fin d) (u v : Fin 2) :
    (∀ i : {i : Fin (Nat.clog 2 d+1+2) // i ≠ wire d}, viewBits a u i.val = viewBits b v i.val) ↔ a = b := by
  let p := Nat.clog 2 d
  let fit := Nat.le_pow_clog Nat.one_lt_two d
  constructor
  · intro same
    apply (Fin.castLEEmb fit).injective
    apply ((PermutationDecoder.binary p).symm).injective
    funext i
    have ne : V19CanonicalFlagCoordinates.privateBit p 1 i ≠ wire d := by
      intro eq
      have values : 2+i.val = p+2 := congrArg Fin.val eq
      omega
    have h := same ⟨V19CanonicalFlagCoordinates.privateBit p 1 i,ne⟩
    change (basis (p+1+2)).symm (V19CanonicalFlagCoordinates.address fit (finProdFinEquiv (a,u))) (V19CanonicalFlagCoordinates.privateBit p 1 i) =
      (basis (p+1+2)).symm (V19CanonicalFlagCoordinates.address fit (finProdFinEquiv (b,v))) (V19CanonicalFlagCoordinates.privateBit p 1 i) at h
    rw [V19CanonicalFlagCoordinates.privateBit_eq, V19CanonicalFlagCoordinates.privateBit_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h
  · rintro rfl ⟨i,hi⟩
    change (basis (p+1+2)).symm (V19CanonicalFlagCoordinates.address fit (finProdFinEquiv (a,u))) i =
      (basis (p+1+2)).symm (V19CanonicalFlagCoordinates.address fit (finProdFinEquiv (a,v))) i
    rw [V19CanonicalFlagCoordinates.basis_address, V19CanonicalFlagCoordinates.basis_address]
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, implies_true]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_succ, Fin.cons_zero, implies_true]
      · simp only [Fin.cons_succ]
        refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · intro _
          simp only [Fin.append_left]
        · intro no
          exfalso
          apply no
          apply Fin.ext
          change p+k.val+1+1 = p+2+0
          omega

private theorem restricted_entry {d : ℕ} (a b : Fin d) (u v : Fin 2) :
    (physical d).restricted (finProdFinEquiv (a,u)) (finProdFinEquiv (b,v)) =
      if a = b then hMatrix ((PermutationDecoder.binary 1).symm u 0) ((PermutationDecoder.binary 1).symm v 0) else 0 := by
  unfold V19PhysicalWorkspace.Program.restricted V19PhysicalWorkspace.Program.E
  rw [← Matrix.mul_assoc, OwfCommit.V19PhysicalGateSupport.mul_inclusion,
    OwfCommit.V19PhysicalGateSupport.adjoint_mul]
  change run (physical d).forward (Fin.castLEEmb (physical d).capacity (finProdFinEquiv (a,u)))
    (Fin.castLEEmb (physical d).capacity (finProdFinEquiv (b,v))) = _
  have word : run (physical d).forward = (hadamard (wire d)).val := by
    simp only [physical, run, Matrix.one_mul, step_forward, Local.denote]
  rw [word]
  let fit := Nat.le_pow_clog Nat.one_lt_two d
  have low (a : Fin d) (u : Fin 2) : viewBits a u (wire d) = (PermutationDecoder.binary 1).symm u 0 := by
    change (basis _).symm (V19CanonicalFlagCoordinates.address fit (finProdFinEquiv (a,u))) (V19CanonicalFlagCoordinates.workBit _ 1 0) = _
    rw [V19CanonicalFlagCoordinates.workBit_eq, Equiv.symm_apply_apply]
  have entry := h_entry (wire d) (viewBits a u) (viewBits b v)
  simp only [viewBits, Equiv.apply_symm_apply] at entry
  refine entry.trans ?_
  change (if ∀ j : {j // j ≠ wire d}, viewBits a u j.val = viewBits b v j.val then
      hMatrix (viewBits a u (wire d)) (viewBits b v (wire d)) else 0) = _
  by_cases h : a = b
  · rw [ite_eq_left ((spectators a b u v).mpr h), ite_eq_left h, low, low]
  · rw [ite_eq_right (fun s => h ((spectators a b u v).mp s)), ite_eq_right h]

private theorem zero_coordinate : PermutationDecoder.binary 1 (fun _ => false) = 0 := by decide

private theorem match_coordinate (u : Fin 2) : (PermutationDecoder.binary 1).symm u 0 = decide (u = 1) := by
  fin_cases u <;> decide

private theorem forward_entry {d : ℕ} (a b : Fin d) (u : Fin 2) :
    ((physical d).circuit (preserves d)).forward (finProdFinEquiv (a,u)) b =
      if a = b then invSqrtTwo else 0 := by
  let C := (physical d).circuit (preserves d)
  have init : C.zero = 0 := zero_coordinate
  change (C.U * C.Z) (finProdFinEquiv (a,u)) b = _
  rw [Circuit.Z, init, Matrix.mul_apply]
  change (∑ j : Fin (d*2), (physical d).restricted (finProdFinEquiv (a,u)) j *
    OwfCommit.RewindCircuit.zeroEmbedding d (0 : Fin 2) j b) = _
  rw [Finset.sum_eq_single_of_mem (finProdFinEquiv (b,(0 : Fin 2))) (Finset.mem_univ _)]
  · simp only [OwfCommit.RewindCircuit.zeroEmbedding, ite_true, mul_one]
    change (physical d).restricted (finProdFinEquiv (a,u)) (finProdFinEquiv (b,(0 : Fin 2))) = _
    rw [restricted_entry, match_coordinate 0]
    simp [hMatrix]
  · intro j _ ne
    simp [OwfCommit.RewindCircuit.zeroEmbedding, ne]

theorem matched_kraus {d : ℕ} (u : Fin 2) :
    KrausEquality.matchedKraus ((physical d).circuit (preserves d)) u =
      if u = 1 then invSqrtTwo • (1 : Operator d) else 0 := by
  let C := (physical d).circuit (preserves d)
  let A : Rect d (d*2) := C.M * C.forward
  change (OutputChannel.discard d 2).kraus u * A = _
  ext a b : 1
  rw [OwfCommit.InstrumentDilation.discard_slice]
  change (C.M * C.forward) (finProdFinEquiv (a,u)) b = _
  rw [V19RewindFlags.match_projector,
    EdgeDephasing.selectionProjector, Matrix.diagonal_mul]
  change (if (PermutationDecoder.binary 1).symm (finProdFinEquiv.symm (finProdFinEquiv (a,u))).2 0 then 1 else 0) *
    C.forward (finProdFinEquiv (a,u)) b = _
  rw [Equiv.symm_apply_apply, match_coordinate, forward_entry]
  by_cases h : u = 1 <;> by_cases e : a = b <;> simp [h,e]

private theorem coefficient : star invSqrtTwo * invSqrtTwo = (((1/2 : ℝ)) : ℂ) := by
  have real : star invSqrtTwo = invSqrtTwo := Complex.conj_ofReal _
  rw [real, OwfCommit.V19FiniteGateSet.scale_square]
  norm_num

theorem physical_match {d : ℕ} (ρ : Operator d) :
    KrausEquality.privateAction (KrausEquality.matchedKraus ((physical d).circuit (preserves d))) ρ = (1/2 : ℝ) • ρ := by
  change (∑ u : Fin 2, KrausEquality.matchedKraus ((physical d).circuit (preserves d)) u * ρ *
    (KrausEquality.matchedKraus ((physical d).circuit (preserves d)) u)ᴴ) = _
  simp only [Fin.sum_univ_two, matched_kraus]
  have scalar : (starRingEnd ℂ) invSqrtTwo * invSqrtTwo = (1/2 : ℂ) := by
    change star invSqrtTwo * invSqrtTwo = _
    rw [coefficient]
    norm_num
  norm_num [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, scalar]
  ext a b : 1
  norm_num [Matrix.smul_apply, Complex.real_smul]

theorem native_private (extra : ℕ → ℕ) (J : Round) (ρ : Operator J.d) :
    KrausEquality.privateAction (((native extra).matchedInstrument () protocol J.n J.h J.graph J.d J.i).kraus true) ρ =
      (1/2 : ℝ) • ρ := by
  let I := (native extra).matchedInstrument () protocol J.n J.h J.graph J.d J.i
  have h := OwfCommit.KrausEquality.action_tensor (I.kraus true) ρ (1 : Operator 1)
  change I.branch true (ρ ⊗ₖ (1 : Operator 1)) =
    KrausEquality.privateAction (I.kraus true) ρ ⊗ₖ (1 : Operator 1) at h
  have eq : I.branch true (ρ ⊗ₖ (1 : Operator 1)) = (1/2 : ℝ) • (ρ ⊗ₖ (1 : Operator 1)) :=
    native_match extra J _
  rw [eq] at h
  ext a b : 1
  have point := congrArg (fun M : JointOperator J.d 1 => M (a,0) (b,0)) h.symm
  simpa [Matrix.kronecker_apply] using point

/-- The certificate required by `V19MeasuredSimulator.Generated.exact`.
It applies to the same verifier with any number of extra zero Kraus labels. -/
theorem measured (extra : ℕ → ℕ) (J : Round) (i j : Fin J.d) :
    KrausEquality.privateAction (KrausEquality.matchedKraus ((physical J.d).circuit (preserves J.d)))
      (Matrix.single i j 1) =
    KrausEquality.privateAction (((native extra).matchedInstrument () protocol J.n J.h J.graph J.d J.i).kraus true)
      (Matrix.single i j 1) := by
  rw [physical_match, native_private]

theorem reference_match (extra : ℕ → ℕ) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    ((physical J.d).circuit (preserves J.d)).matchedOutput (jointToOperator ρ) =
      jointToOperator (((native extra).matchedInstrument () protocol J.n J.h J.graph J.d J.i).branch true ρ) :=
  KrausEquality.matchedOutput_eq_branch_of_matrixUnits _ _ (measured extra J) ρ

end Physical

end
end OwfCommit.V19VerifierScopeWitness
