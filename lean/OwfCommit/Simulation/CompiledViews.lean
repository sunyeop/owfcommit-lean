import OwfCommit.Arguments.RelationEncoding
import OwfCommit.Arguments.StatementRegister

/-!
# Verifier views under the graph reduction

Both experiments prepare the source statement in a private register, run the graph
protocol or its simulator, and discard the statement register. This common readout gives
a trace-distance bound on the joint state of the original private register and
reference.
-/

namespace OwfCommit.CompiledViews

open ArgumentReduction ClassicalInteraction HamiltonianProtocol Matrix OutputChannel
open RelationExecution VerifierSimulation
open scoped ComplexOrder Kronecker

noncomputable section

/-- The basis label of the self-delimiting statement register. -/
def statementIndex (x : Message) : Fin (StatementRegister.width x) := StatementRegister.index x

theorem statementIndex_bit (x : Message) (i : ℕ) :
    (StatementRegister.unpack (statementIndex x).val).1.getD i false = x.getD i false := by
  have h : StatementRegister.unpack (statementIndex x).val = (x, 0) := by
    simpa [statementIndex, StatementRegister.index, StatementRegister.pack] using
      StatementRegister.unpack_pack x 0
  rw [h]

/-- Prepare the original public statement in a private computational-basis register. -/
def embed (x : Message) (d : ℕ) : Matrix (Fin (d * StatementRegister.width x)) (Fin d) ℂ :=
  ((discard d (StatementRegister.width x)).kraus (statementIndex x))ᴴ

theorem embed_entry (x : Message) {d : ℕ} (k : Fin (d * StatementRegister.width x)) (j : Fin d) :
    embed x d k j = if k = finProdFinEquiv (j, statementIndex x) then 1 else 0 := by
  change star (if k = finProdFinEquiv (j, statementIndex x) then (1 : ℂ) else 0) = _
  split <;> simp

/-- Every basis row in the embedding decodes to its source statement and private basis index. -/
theorem decode_embedded_basis (x : Message) {d : ℕ} (k : Fin (d * StatementRegister.width x))
    (j : Fin d) (h : embed x d k j ≠ 0) :
    StatementRegister.decode (d * StatementRegister.width x) k.val = (x, j.val, d) := by
  by_cases hk : k = finProdFinEquiv (j, statementIndex x)
  · rw [hk]
    exact StatementRegister.decode_basis x j
  · simp [embed_entry, hk] at h

theorem embed_isometry (x : Message) (d : ℕ) : (embed x d)ᴴ * embed x d = 1 := by
  ext i j : 1
  let a := statementIndex x
  rw [embed, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply]
  change (∑ k : Fin (d * StatementRegister.width x),
    (if k = finProdFinEquiv (i, a) then (1 : ℂ) else 0) *
      star (if k = finProdFinEquiv (j, a) then (1 : ℂ) else 0)) = (1 : Operator d) i j
  by_cases h : i = j
  · simp [Matrix.one_apply, h]
  · simp [h, Ne.symm h]

def encoding (Verifier : Type) : RelationEncoding.Encoding Verifier where
  width _ _ x d := d * StatementRegister.width x
  embed _ _ := embed
  isometry _ _ := embed_isometry

theorem encoding_clog_le (Verifier : Type) (A : Verifier) (n : ℕ) (x : Message) (d : ℕ) :
    Nat.clog 2 ((encoding Verifier).width A n x d) ≤ Nat.clog 2 d + 2 * x.length + 1 :=
  StatementRegister.padded_clog_le x d

private def lifted {d e : ℕ} (r : ℕ) (A : Matrix (Fin e) (Fin d) ℂ) :
    Matrix (Fin (e * r)) (Fin (d * r)) ℂ :=
  (A ⊗ₖ (1 : Operator r)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

private theorem lifted_mul {d e f : ℕ} (r : ℕ)
    (A : Matrix (Fin f) (Fin e) ℂ) (B : Matrix (Fin e) (Fin d) ℂ) :
    lifted r (A * B) = lifted r A * lifted r B := by
  simp only [lifted, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem lifted_conj {d e : ℕ} (r : ℕ) (A : Matrix (Fin e) (Fin d) ℂ) :
    (lifted r A)ᴴ = lifted r Aᴴ := by
  rw [lifted, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  rfl

private theorem lifted_sum {ι : Type} [Fintype ι] {d e : ℕ} (r : ℕ)
    (A : ι → Matrix (Fin e) (Fin d) ℂ) : lifted r (∑ i, A i) = ∑ i, lifted r (A i) := by
  ext i j : 1
  simp [lifted, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Extend a dimension-changing private channel by the identity on the reference. -/
def withReference {d e : ℕ} (C : Channel d e) (r : ℕ) : Channel (d * r) (e * r) where
  rank := C.rank
  kraus j := lifted r (C.kraus j)
  complete := by
    simp only [lifted_conj, ← lifted_mul, ← lifted_sum, C.complete]
    simp [lifted]

private theorem flatten_conjugate {d e r : ℕ} (A : Matrix (Fin e) (Fin d) ℂ)
    (ρ : JointOperator d r) :
    jointToOperator ((A ⊗ₖ (1 : Operator r)) * ρ * (A ⊗ₖ (1 : Operator r))ᴴ) =
      lifted r A * jointToOperator ρ * (lifted r A)ᴴ := by
  simp only [lifted, jointToOperator, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

private theorem branch_flat {d r : ℕ} (I : Instrument Unit d) (ρ : JointOperator d r) :
    jointToOperator (I.branch () ρ) =
      ∑ j, lifted r (I.kraus () j) * jointToOperator ρ * (lifted r (I.kraus () j))ᴴ := by
  ext i j : 1
  simp only [Instrument.branch, jointToOperator, Matrix.submatrix_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact congrFun (congrFun (flatten_conjugate (I.kraus () k) ρ) i) j

private theorem sum_indices {a b : ℕ} {M : Type} [AddCommMonoid M] (f : Fin a → Fin b → M) :
    (∑ k : Fin (a * b), f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      ∑ i, ∑ j, f i j := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  exact Fintype.sum_prod_type (fun p : Fin a × Fin b => f p.1 p.2)

private theorem unit_complete {e : ℕ} (I : Instrument Unit e) :
    (∑ j, (I.kraus () j)ᴴ * I.kraus () j) = 1 := by
  simpa using I.complete

/-- Compose preparation, the graph instrument, and private readout into a source instrument. -/
private def wrap {d e : ℕ} (C : Channel e d) (J : Matrix (Fin e) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) (I : Instrument Unit e) : Instrument Unit d where
  rank _ := I.rank () * C.rank
  kraus _ k := C.kraus (finProdFinEquiv.symm k).2 * I.kraus () (finProdFinEquiv.symm k).1 * J
  complete := by
    rw [Fintype.sum_unique]
    have h (j : Fin (I.rank ())) :
        (∑ a, (C.kraus a * I.kraus () j * J)ᴴ * (C.kraus a * I.kraus () j * J)) =
          Jᴴ * ((I.kraus () j)ᴴ * I.kraus () j) * J := by
      calc
        _ = Jᴴ * (I.kraus () j)ᴴ * (∑ a, (C.kraus a)ᴴ * C.kraus a) * I.kraus () j * J := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [C.complete, Matrix.mul_one, Matrix.mul_assoc Jᴴ]
    rw [sum_indices fun j a => (C.kraus a * I.kraus () j * J)ᴴ * (C.kraus a * I.kraus () j * J)]
    simp_rw [h]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, unit_complete, Matrix.mul_one, hJ]

private theorem wrap_apply {d e r : ℕ} (C : Channel e d) (J : Matrix (Fin e) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) (I : Instrument Unit e) (ρ : JointOperator d r) :
    jointToOperator ((wrap C J hJ I).branch () ρ) = (withReference C r).apply
      (jointToOperator (I.branch () ((J ⊗ₖ (1 : Operator r)) * ρ * (J ⊗ₖ (1 : Operator r))ᴴ))) := by
  rw [branch_flat, branch_flat]
  simp only [wrap, Channel.apply, withReference, Matrix.mul_sum, Matrix.sum_mul]
  let term (j : Fin (I.rank ())) (a : Fin C.rank) :=
    let K := lifted r (C.kraus a * I.kraus () j * J)
    K * jointToOperator ρ * Kᴴ
  change (∑ k : Fin (I.rank () * C.rank), term (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2) = _
  rw [sum_indices term, Finset.sum_comm]
  rw [flatten_conjugate J ρ]
  simp only [term, lifted_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rfl

/-- Drop the temporary statement register after the graph interaction while retaining the
    verifier's original private register and the full reference. -/
def readout (x : Message) (d r : ℕ) : Channel ((d * StatementRegister.width x) * r) (d * r) :=
  withReference (discard d (StatementRegister.width x)) r

/-- Readout sums the diagonal of the statement register, including on off-diagonal
    entries of the verifier and reference registers. -/
theorem readout_entry {x : Message} {d r : ℕ} (ρ : JointOperator (d * StatementRegister.width x) r)
    (i j : Fin d) (u v : Fin r) :
    (readout x d r).apply (jointToOperator ρ) (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      ∑ a : Fin (StatementRegister.width x), ρ (finProdFinEquiv (i, a), u) (finProdFinEquiv (j, a), v) := by
  let K (a : Fin (StatementRegister.width x)) := lifted r ((discard d (StatementRegister.width x)).kraus a)
  have hK (a : Fin (StatementRegister.width x)) (i : Fin d) (u : Fin r)
      (k : Fin ((d * StatementRegister.width x) * r)) :
      K a (finProdFinEquiv (i, u)) k =
        if k = finProdFinEquiv (finProdFinEquiv (i, a), u) then 1 else 0 := by
    obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [K, lifted, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
    change (if p = finProdFinEquiv (i, a) then (1 : ℂ) else 0) * (1 : Operator r) u q = _
    by_cases hp : p = finProdFinEquiv (i, a)
    · simp [hp, Matrix.one_apply, eq_comm]
    · simp [hp]
  change (∑ a : Fin (StatementRegister.width x), K a * jointToOperator ρ * (K a)ᴴ)
    (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) = _
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hrow (k : Fin ((d * StatementRegister.width x) * r)) :
      (K a * jointToOperator ρ) (finProdFinEquiv (i, u)) k =
        jointToOperator ρ (finProdFinEquiv (finProdFinEquiv (i, a), u)) k := by
    simp [Matrix.mul_apply, hK, ite_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hrow, hK]
  simp only [apply_ite, star_one, star_zero, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, jointToOperator, Matrix.submatrix_apply, Equiv.symm_apply_apply]

private def sourceInstrument (x : Message) (d : ℕ) (I : Instrument Unit (d * StatementRegister.width x)) :
    Instrument Unit d := wrap (discard d _) (embed x d) (embed_isometry x d) I

private def identityInstrument (d : ℕ) : Instrument Unit d where
  rank _ := 1
  kraus _ _ := 1
  complete := by simp

/-- The source presentation of the graph protocol. It keeps the entire graph verifier carrier.
    The source simulator runs the graph simulator on the public reduction and the statement
    register. Witness translation is confined to the honest execution. -/
def model {K R} (D : WitnessPreservingReduction K R) (V : ViewModel) : RelationViewModel where
  Verifier := V.Verifier
  Simulator := V.Simulator
  real A P n x w d :=
    match D.translate n x w with
    | none => identityInstrument d
    | some order => sourceInstrument x d
        (V.real A P n (D.target n x).vertices (D.target n x).graph (orderedCycle order) _)
  simulated S P n x d := sourceInstrument x d
    (V.simulated S P n (D.target n x).vertices (D.target n x).graph _)

/-- Replacing a true witness leaves the graph simulator's full output state unchanged. -/
theorem simulated_witness_independent {K R} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (V : ViewModel) (A : V.Verifier) (S : V.Simulator) (n : ℕ) (X : TrueSample R)
    (w : Message) (hw : R X.statement w) :
    (V.views P A S n (RelationEncoding.graphInput D (encoding V.Verifier) A n X)).state true =
      (V.views P A S n (RelationEncoding.graphInput D (encoding V.Verifier) A n
        { X with witness := w, valid := hw })).state true := rfl

/-- The source output equals the graph output followed by the same readout in either
experiment. -/
theorem output {K R} (D : WitnessPreservingReduction K R) (P : BitProtocol) (V : ViewModel)
    (A : V.Verifier) (S : V.Simulator) (n : ℕ) (X : TrueSample R) (b : Bool) :
    ((model D V).views P A S n X).state b =
      (readout X.statement X.privateDim X.referenceDim).apply
        ((V.views P A S n (RelationEncoding.graphInput D (encoding V.Verifier) A n X)).state b) := by
  cases b
  · have hreal : (model D V).real A P n X.statement X.witness X.privateDim =
        sourceInstrument X.statement X.privateDim
          (V.real A P n (D.target n X.statement).vertices (D.target n X.statement).graph
            (orderedCycle (RelationEncoding.ordering D n X)) _) := by
      unfold model
      dsimp only
      rw [RelationEncoding.translate_ordering D n X]
    change jointToOperator (((model D V).real A P n X.statement X.witness X.privateDim).branch () X.initial) = _
    rw [hreal]
    exact wrap_apply _ _ (embed_isometry X.statement X.privateDim) _ X.initial
  · exact wrap_apply _ _ (embed_isometry X.statement X.privateDim) _ X.initial

/-- Both branches of the compiler have the same private readout. -/
def compilation {K R} (D : WitnessPreservingReduction K R) (P : BitProtocol)
    (V : ViewModel) : RelationEncoding.Compilation D P (model D V) V where
  toGraph := id
  fromGraph _ := id
  input := encoding V.Verifier
  readout _ _ _ := readout
  output := output D P V

/-- Discarding the statement register cannot increase the distinguishing advantage. -/
theorem traceDistance_le {K R} (D : WitnessPreservingReduction K R) (P : BitProtocol)
    (V : ViewModel) (A : V.Verifier) (S : V.Simulator) (n : ℕ) (X : TrueSample R) :
    ((model D V).views P A S n X).traceDistance ≤
      (V.views P A S n (RelationEncoding.graphInput D (encoding V.Verifier) A n X)).traceDistance :=
  ((readout X.statement X.privateDim X.referenceDim).testsThrough (output D P V A S n X)).distance_le

/-- A simulator for the graph model induces statistical simulation on the original relation. -/
theorem statisticalSimulation {K R} (D : WitnessPreservingReduction K R) (P : BitProtocol)
    (V : ViewModel) (h : V.StatisticalSimulation P) : (model D V).StatisticalSimulation P R :=
  (compilation D P V).toVerifierCompilation.secure h

end
end OwfCommit.CompiledViews
