import OwfCommit.Arguments.Verifiers.OperationalVerifierChannel

/-! A native family whose actual abort view is an initialized,
finite-gate quantum channel on the verifier's memory. -/
namespace OwfCommit.OperationalVerifier

open Matrix ClassicalInteraction SimulatorCost GuessCircuitCost VerifiedSimulation
open HamiltonianProtocol InstrumentComposition MatrixSessionHybrid
open OperationalVerifierChannel
open scoped Classical ComplexOrder BigOperators ENNReal Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev protocol := VerifierScope.protocol

def actual (A : Code) (d : ℕ) : Instrument Unit d :=
  if eq : d = A.memory then eq.symm ▸ A.channel else VerifierScope.paddedIdentity d 0

def physical (A : Code) (d : ℕ) : PhysicalWorkspace.Program d :=
  if eq : d = A.memory then eq.symm ▸ A.physical else VerifierScopeWitness.physical d

theorem preserves (A : Code) (d : ℕ) : (physical A d).Preserves := by
  by_cases eq : d = A.memory
  · subst d
    simpa [physical] using A.preserves
  · simpa [physical,eq] using VerifierScopeWitness.preserves d

open private OwfCommit.VerifierScope.abort from OwfCommit.Model.VerifierScope
open private OwfCommit.VerifierScopeWitness.abort_branch OwfCommit.VerifierScopeWitness.mix_constant
  OwfCommit.VerifierScopeWitness.zero_tree_branch from OwfCommit.Model.VerifierScopeWitness
open private OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.fullFamily OwfCommit.VerifiedSimulation.Replies.cycleFamily from OwfCommit.Simulation.VerifiedSimulation

def logic {d : ℕ} (I : Instrument Unit d) (P : BitProtocol) (n h : ℕ) : WireLogic P n h d where
  pre := {
    History := Unit
    start := ()
    step := fun _ _ => ⟨∅,fun _ _ => sample (PMF.pure none) d⟩
    advance := fun _ _ _ => ()
    challenge := fun _ => OwfCommit.VerifierScope.abort d }
  commitments := fun _ _ => []
  deliver := fun _ _ => I
  abortView := fun _ => I

def native : NativePrograms where
  Verifier := Code
  round A P n h _ d _ := logic (actual A d) P n h

private theorem reply {n h d : ℕ} (I : Instrument Unit d) (G : Graph h) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : MatrixGuess.CycleTapes protocol n C)
    (hist : (logic I protocol n h).pre.Context) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredReply ((logic I protocol n h).replies G)
      guess C tapes hist).branch true ρ = if guess.isSome then I.branch () ρ else 0 := by
  cases hh : hist.2 <;> cases guess <;>
    simp [OwfCommit.VerifiedSimulation.Replies.measuredReply,hh,thenBranch_branch,Fintype.sum_option,
      WireLogic.replies,logic,OwfCommit.VerifierScopeWitness.abort_branch,mark_branch]

private theorem trial {n h d : ℕ} (I : Instrument Unit d) (G : Graph h) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : MatrixGuess.CycleTapes protocol n C) (input : Graph h) {r : ℕ}
    (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial ((logic I protocol n h).replies G)
      guess C tapes input).branch true ρ = if guess.isSome then I.branch () ρ else 0 := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial
  exact OwfCommit.VerifierScopeWitness.zero_tree_branch _ _ _ _ _ _ _
    (fun hist => reply I G guess C tapes hist ρ)

theorem native_match (A : Code) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    (native.matchedInstrument A protocol J.n J.h J.graph J.d J.i).branch true ρ =
      (1/2 : ℝ) • (actual A J.d).branch () ρ := by
  let I := actual A J.d
  let R := (logic I protocol J.n J.h).replies J.graph
  let μ := PermutationDecoder.fromBits J.h J.n
  let F := OwfCommit.VerifiedSimulation.Replies.fullFamily R J.graph μ
  let C := OwfCommit.VerifiedSimulation.Replies.cycleFamily R μ
    (fun π e => decide (e ∈ orderedCycle π)) orderedCycle
  have full : F.branch true ρ = I.branch () ρ :=
    OwfCommit.VerifierScopeWitness.mix_constant μ _ true ρ _ fun π =>
      OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => trial ..)
  have cycle : C.branch true ρ = 0 :=
    OwfCommit.VerifierScopeWitness.mix_constant μ _ true ρ _ fun π =>
      OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => trial ..)
  change (mix (PMF.uniformOfFintype Bool) (fun g => if g then C else F)).branch true ρ = _
  rw [mix_branch,Fintype.sum_bool]
  simp [full,cycle,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,one_div,I]

open private OwfCommit.KrausEquality.action_tensor from OwfCommit.Quantum.KrausEquality

theorem native_private (A : Code) (J : Round) (ρ : Operator J.d) :
    KrausEquality.privateAction ((native.matchedInstrument A protocol J.n J.h J.graph J.d J.i).kraus true) ρ =
      (1/2 : ℝ) • KrausEquality.privateAction ((actual A J.d).kraus ()) ρ := by
  let I := native.matchedInstrument A protocol J.n J.h J.graph J.d J.i
  let K := actual A J.d
  have left := OwfCommit.KrausEquality.action_tensor (I.kraus true) ρ (1 : Operator 1)
  have right := OwfCommit.KrausEquality.action_tensor (K.kraus ()) ρ (1 : Operator 1)
  change I.branch true (ρ ⊗ₖ (1 : Operator 1)) =
    KrausEquality.privateAction (I.kraus true) ρ ⊗ₖ (1 : Operator 1) at left
  change K.branch () (ρ ⊗ₖ (1 : Operator 1)) =
    KrausEquality.privateAction (K.kraus ()) ρ ⊗ₖ (1 : Operator 1) at right
  rw [show I.branch true (ρ ⊗ₖ (1 : Operator 1)) = (1/2 : ℝ) • K.branch () (ρ ⊗ₖ (1 : Operator 1)) from
    native_match A J _, right] at left
  ext a b : 1
  have point := congrArg (fun M : JointOperator J.d 1 => M (a,0) (b,0)) left.symm
  simpa [Matrix.kronecker_apply] using point

private theorem circuit_congr {d : ℕ} {W V : PhysicalWorkspace.Program d} (eq : W = V)
    (hW : W.Preserves) (hV : V.Preserves) : W.circuit hW = V.circuit hV := by
  subst V
  rfl

theorem measured (A : Code) (J : Round) (ρ : Operator J.d) :
    KrausEquality.privateAction (KrausEquality.matchedKraus ((physical A J.d).circuit (preserves A J.d))) ρ =
      KrausEquality.privateAction ((native.matchedInstrument A protocol J.n J.h J.graph J.d J.i).kraus true) ρ := by
  rw [native_private]
  generalize J.d = d at *
  by_cases eq : d = A.memory
  · subst d
    have physicalEq : physical A A.memory = A.physical := dite_eq_left rfl
    have actualEq : actual A A.memory = A.channel := dite_eq_left rfl
    rw [circuit_congr physicalEq (preserves A A.memory) A.preserves,actualEq]
    exact A.matched ρ
  · have physicalEq : physical A d = VerifierScopeWitness.physical d := dite_eq_right eq
    rw [circuit_congr physicalEq (preserves A d) (VerifierScopeWitness.preserves d)]
    rw [VerifierScopeWitness.physical_match]
    congr 1
    unfold actual
    rw [dite_eq_right eq]
    change ρ = ∑ j : Fin (0+1), (if j = 0 then 1 else 0) * ρ *
      (if j = 0 then (1 : Operator d) else 0)ᴴ
    simp

end
end OwfCommit.OperationalVerifier
