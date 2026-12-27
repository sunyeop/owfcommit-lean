import OwfCommit.Quantum.RepeatedChannels

/-!
# Sequential composition of verifier channels

Products of the round Kraus operators describe a verifier whose memory persists between
rounds. The resulting joint output with a reference agrees with the repeated channel model
separately for the real and simulated executions.
-/
namespace OwfCommit.SequentialVerifier

open Matrix ClassicalInteraction HamiltonianProtocol VerifierSimulation RepeatedChannels SequentialSoundness
open scoped Kronecker ComplexOrder
noncomputable section

abbrev Private (d : ℕ) := Instrument Unit d

def identity (d : ℕ) : Private d where
  rank _ := 1
  kraus _ _ := 1
  complete := by simp

def thenDo {d : ℕ} (A B : Private d) : Private d where
  rank _ := A.rank () * B.rank ()
  kraus _ j := let ij := finProdFinEquiv.symm j
               B.kraus () ij.2 * A.kraus () ij.1
  complete := by
    let a := A.kraus ()
    let b := B.kraus ()
    have hA : ∑ i, (a i)ᴴ * a i = 1 := by simpa [a] using A.complete
    have hB : ∑ j, (b j)ᴴ * b j = 1 := by simpa [b] using B.complete
    simp only [Fintype.sum_unique]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
    change ∑ i, ∑ j, ((a i)ᴴ * (b j)ᴴ) * (b j * a i) = 1
    have hh (i) : ∑ j, ((a i)ᴴ * (b j)ᴴ) * (b j * a i) = (a i)ᴴ * a i := by
      simp_rw [show ∀ j, ((a i)ᴴ * (b j)ᴴ) * (b j * a i) =
        (a i)ᴴ * (((b j)ᴴ * b j) * a i) from fun j => by simp [Matrix.mul_assoc]]
      rw [← Matrix.mul_sum, ← Matrix.sum_mul, hB, Matrix.one_mul]
    simpa only [hh] using hA

@[simp] theorem identity_branch {d r} (ρ : JointOperator d r) : (identity d).branch () ρ = ρ := by
  change (∑ _ : Fin 1, ((1 : Operator d) ⊗ₖ (1 : Operator r)) * ρ *
    ((1 : Operator d) ⊗ₖ (1 : Operator r))ᴴ) = ρ
  simp

theorem thenDo_branch {d r} (A B : Private d) (ρ : JointOperator d r) :
    (thenDo A B).branch () ρ = B.branch () (A.branch () ρ) := by
  let a := fun i => extendReference d r (A.kraus () i)
  let b := fun j => extendReference d r (B.kraus () j)
  have extend (U V : Operator d) : extendReference d r (U * V) =
      extendReference d r U * extendReference d r V := by
    change (U * V) ⊗ₖ (1 : Operator r) = (U ⊗ₖ 1) * (V ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  let k (idx : Fin (A.rank () * B.rank ())) := let ij := finProdFinEquiv.symm idx
                                               extendReference d r (B.kraus () ij.2 * A.kraus () ij.1)
  change (∑ j, k j * ρ * (k j)ᴴ) = ∑ j, b j * (∑ i, a i * ρ * (a i)ᴴ) * (b j)ᴴ
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [k, Equiv.symm_apply_apply, extend, a, b, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Matrix.mul_assoc]

def sequence {d : ℕ} : List (Private d) → Private d
  | [] => identity d
  | A :: As => thenDo A (sequence As)

theorem sequence_branch {d r} (L : List (PrivatePair d)) (b : Bool) (ρ : JointOperator d r) :
    jointToOperator ((sequence (L.map (fun C => if b then C.2 else C.1))).branch () ρ) =
      RepeatedChannels.run (·.select b) (L.map (PrivatePair.lift r)) (jointToOperator ρ) := by
  induction L generalizing ρ with
  | nil => simp [sequence, RepeatedChannels.run]
  | cons C rest ih =>
    cases b <;> simp only [List.map_cons, Bool.false_eq_true, ite_false, ite_true, sequence,
      thenDo_branch, RepeatedChannels.run, PrivatePair.lift, Pair.select,
      liftPrivate_apply_instrument] <;> apply ih

/-- These program carriers are arbitrary. All memory, including the
    transcript and an abort flag, can persist between their private rounds. -/
structure Schedule where
  Verifier : Type
  Simulator : Type
  compile : Verifier → Simulator
  real : Verifier → BitProtocol → (n h : ℕ) → Graph h → Cycle h → (d : ℕ) →
    Fin (logSquaredRounds n) → Private d
  simulated : Simulator → BitProtocol → (n h : ℕ) → Graph h → (d : ℕ) →
    Fin (logSquaredRounds n) → Private d

def Schedule.model (S : Schedule) : ViewModel where
  Verifier := S.Verifier
  Simulator := S.Simulator
  real A P n h G C d := sequence (List.ofFn (S.real A P n h G C d))
  simulated A P n h G d := sequence (List.ofFn (S.simulated A P n h G d))

def Schedule.programs (S : Schedule) (P : BitProtocol) : Programs S.model where
  compile := S.compile
  realRound A := S.real A P
  simulatedRound A := S.simulated A P

/-- The full-channel output follows by multiplying the actual round Kraus
    operators. It holds on every initial state jointly with its reference. -/
theorem Schedule.output (S : Schedule) (P : BitProtocol) (A : S.Verifier) (n : ℕ) (X : TrueInput)
    (b : Bool) : (S.model.views P A (S.compile A) n X).state b =
      ((S.programs P).experiment A n X).views.state b := by
  let L : List (PrivatePair X.privateDim) := List.ofFn fun i =>
    (S.real A P n X.vertices X.graph X.witness X.privateDim i,
     S.simulated (S.compile A) P n X.vertices X.graph X.privateDim i)
  have real : L.map Prod.fst = List.ofFn (S.real A P n X.vertices X.graph X.witness X.privateDim) := by
    simp [L, Function.comp_def]
  have sim : L.map Prod.snd = List.ofFn (S.simulated (S.compile A) P n X.vertices X.graph X.privateDim) := by
    simp [L, Function.comp_def]
  cases b
  · change jointToOperator ((sequence _).branch () X.initial) =
      run (·.select false) (L.map (PrivatePair.lift X.referenceDim)) (jointToOperator X.initial)
    rw [← real]
    exact sequence_branch L false X.initial
  · change jointToOperator ((sequence _).branch () X.initial) =
      run (·.select true) (L.map (PrivatePair.lift X.referenceDim)) (jointToOperator X.initial)
    rw [← sim]
    exact sequence_branch L true X.initial

end
end OwfCommit.SequentialVerifier
