import OwfCommit.Arguments.Verifiers.ScopeGenerator

/-! Exact physical channels for a family of aborting verifiers. The native
channel executes a fixed gate word with an initialized control bit and
discards its environment. The simulator uses H in place of that initialization
and selects the corresponding flag. -/
namespace OwfCommit.OperationalVerifierChannel

open Matrix ClassicalInteraction RewindCircuit SimulatorCost FiniteGateSet
open CanonicalFlagCoordinates (workBit address capacity workBit_eq)
open PhysicalGateSupport PhysicalWorkspace
open scoped Classical BigOperators

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

structure Code where
  memory : ℕ
  extra : ℕ
  body : FiniteFlagPhase.WireWord (Nat.clog 2 memory + (extra+1) + 2)
  within : body.all (stepBlockCheck (memory*2^(extra+1))) = true
  fixedFlag : ∀ s ∈ body, (target s.1.command).map Fin.val ≠ some (Nat.clog 2 memory + 2)

namespace Code

variable (A : Code)

abbrev width := Nat.clog 2 A.memory + (A.extra+1) + 2
abbrev work := A.memory*2^(A.extra+1)
abbrev flag : Fin A.width := workBit (Nat.clog 2 A.memory) (A.extra+1) 0

abbrev program (word : FiniteFlagPhase.WireWord A.width) : Program A.memory :=
  ⟨A.extra+1, Nat.succ_pos _, word⟩

abbrev physical : Program A.memory := A.program (stepOf (.h A.flag) :: A.body)

abbrev ordinary : Program A.memory := A.program (stepOf (.x A.flag) :: A.body)

noncomputable section

private theorem check_gate (g : Local A.width) (targetFlag : target g = some A.flag) :
    blockCheck A.work g = true := by
  apply blockCheck_low
  intro i hi
  have eq := Option.some.inj (hi.symm.trans targetFlag)
  subst i
  change Nat.clog 2 A.memory+(A.extra+1)+2-(Nat.clog 2 A.memory+2+0) ≤ A.extra+1
  omega

theorem preserves : A.physical.Preserves := by
  apply A.physical.checked
  exact Bool.and_eq_true_iff.mpr ⟨A.check_gate _ rfl,A.within⟩

theorem ordinary_preserves : A.ordinary.Preserves := by
  apply A.ordinary.checked
  exact Bool.and_eq_true_iff.mpr ⟨A.check_gate _ rfl,A.within⟩

open private OwfCommit.PhysicalGateSupport.entry_zero
  OwfCommit.PhysicalGateSupport.mul_inclusion OwfCommit.PhysicalGateSupport.adjoint_mul
  from OwfCommit.Circuits.Gates.PhysicalGateSupport
open private OwfCommit.RewindCircuit.zeroEmbedding OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul
  OwfCommit.RewindCircuit.projector from OwfCommit.Simulation.RewindCircuit
open private OwfCommit.VerifierScopeWitness.coefficient from OwfCommit.Model.VerifierScopeWitness

private theorem step_fixed {q : ℕ} (f : Fin q) (s : Step gates (2^q))
    (fixed : (target s.1.command).map Fin.val ≠ some f.val)
    (i j : Fin (2^q)) (different : (basis q).symm i f ≠ (basis q).symm j f) :
    step s i j = 0 := by
  obtain ⟨⟨w,dim,g⟩,inv⟩ := s
  have same : w = q := Nat.pow_right_injective Nat.one_lt_two dim
  subst w
  obtain ⟨y,rfl⟩ := (basis q).surjective i
  obtain ⟨x,rfl⟩ := (basis q).surjective j
  simp only [Equiv.symm_apply_apply] at different
  have safe : target g ≠ some f := fun h => fixed (by simp [h])
  exact OwfCommit.PhysicalGateSupport.entry_zero g inv y x
    (fun h => different (congrFun h f))
    (fun h => different ((congrFun h f).trans (image_spectator g x f safe)))

private theorem run_fixed {q : ℕ} (f : Fin q) (word : List (Step gates (2^q)))
    (fixed : ∀ s ∈ word, (target s.1.command).map Fin.val ≠ some f.val)
    (i j : Fin (2^q)) (different : (basis q).symm i f ≠ (basis q).symm j f) :
    run word i j = 0 := by
  induction word generalizing i j with
  | nil =>
    have ne : i ≠ j := fun h => different (congrArg (fun k => (basis q).symm k f) h)
    simp [run,ne]
  | cons first later ih =>
    rw [run,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases same : (basis q).symm i f = (basis q).symm k f
    · rw [step_fixed f first (fixed _ List.mem_cons_self) k j (fun h => different (same.trans h)),
        mul_zero]
    · rw [ih (fun s h => fixed s (List.mem_cons_of_mem _ h)) i k same,zero_mul]

private abbrev fit := Nat.le_pow_clog Nat.one_lt_two A.memory

private theorem entry (w : FiniteFlagPhase.WireWord A.width) (i j : Fin A.work) :
    (A.program w).restricted i j = run w (address A.fit i) (address A.fit j) := by
  change ((QubitSubspace.inclusion (capacity A.fit (A.extra+1)))ᴴ *
    (run w * QubitSubspace.inclusion (capacity A.fit (A.extra+1)))) i j = _
  rw [← Matrix.mul_assoc,OwfCommit.PhysicalGateSupport.mul_inclusion,
    OwfCommit.PhysicalGateSupport.adjoint_mul]
  rfl

private abbrev fairC := A.physical.circuit A.preserves
private abbrev sourceC := A.ordinary.circuit A.ordinary_preserves
private abbrev flagAt (j : Fin A.work) := (basis A.width).symm (address A.fit j) A.flag

private theorem matchFlag_eq (j : Fin A.work) : A.fairC.matchFlag j = A.flagAt j :=
  (workBit_eq A.fit j 0).symm

private theorem body_commutes :
    A.fairC.M * (A.program A.body).restricted = (A.program A.body).restricted * A.fairC.M := by
  ext i j : 1
  rw [Circuit.M,OwfCommit.RewindCircuit.projector,
    Matrix.diagonal_mul,Matrix.mul_diagonal,A.matchFlag_eq,A.matchFlag_eq,A.entry]
  by_cases same : A.flagAt i = A.flagAt j
  · rw [same]
    rcases h : A.flagAt j <;> simp
  · rw [run_fixed A.flag A.body A.fixedFlag _ _ same,zero_mul,mul_zero]

private theorem h_x_entry {q : ℕ} (f : Fin q) (out inp : Bits q) (blank : inp f = false) :
    (if out f then (1 : ℂ) else 0) * step (stepOf (.h f)) (basis q out) (basis q inp) =
      invSqrtTwo * step (stepOf (.x f)) (basis q out) (basis q inp) := by
  rw [step_forward,step_forward]
  change _ * (hadamard f).val _ _ = invSqrtTwo * (Local.denote (.x f)).val _ _
  rw [h_entry,x_entry,blank]
  have iffFlip : out = Function.update inp f true ↔
      out f = true ∧ ∀ i : {i : Fin q // i ≠ f}, out i.val = inp i.val := by
    constructor
    · rintro rfl
      exact ⟨Function.update_self ..,fun i => Function.update_of_ne i.property ..⟩
    · rintro ⟨on,same⟩
      funext i
      by_cases eq : i = f
      · subst i
        simpa only [Function.update_self] using on
      · rw [Function.update_of_ne eq]
        exact same ⟨i,eq⟩
  simp only [Bool.not_false,iffFlip]
  by_cases same : ∀ i : {i : Fin q // i ≠ f}, out i.val = inp i.val
  · rw [ite_eq_left same]
    cases out f <;> simp [hMatrix,same]
  · have fail : ¬ (out f = true ∧ ∀ i : {i : Fin q // i ≠ f}, out i.val = inp i.val) :=
      fun h => same h.2
    simp only [ite_eq_right same,ite_eq_right fail,mul_zero]

private theorem balanced_column :
    A.fairC.M * ((A.program [stepOf (.h A.flag)]).restricted * A.fairC.Z) =
      invSqrtTwo • ((A.program [stepOf (.x A.flag)]).restricted * A.fairC.Z) := by
  ext i j : 1
  rw [Circuit.M,OwfCommit.RewindCircuit.projector,
    Matrix.diagonal_mul,A.matchFlag_eq]
  let k : Fin A.work := finProdFinEquiv (j,A.fairC.zero)
  have blank : A.flagAt k = false := by
    rw [show A.flagAt k = A.fairC.matchFlag k from (A.matchFlag_eq k).symm]
    change (PermutationDecoder.binary (A.extra+1)).symm (finProdFinEquiv.symm (finProdFinEquiv
      (j,PermutationDecoder.binary (A.extra+1) (fun _ => false)))).2 0 = false
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have initEntry (T : Operator A.work) : (T * A.fairC.Z) i j = T i k := by
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [Circuit.Z,OwfCommit.RewindCircuit.zeroEmbedding,k]
    · intro a _ ne
      simp [Circuit.Z,OwfCommit.RewindCircuit.zeroEmbedding,k,ne]
  simp only [Matrix.smul_apply,initEntry,A.entry,run,Matrix.one_mul,smul_eq_mul]
  have point := h_x_entry A.flag ((basis A.width).symm (address A.fit i))
    ((basis A.width).symm (address A.fit k)) blank
  simpa only [Equiv.apply_symm_apply] using point

private theorem restricted_cons (g : Local A.width) (checked : blockCheck A.work g = true) :
    (A.program (stepOf g :: A.body)).restricted =
      (A.program A.body).restricted * (A.program [stepOf g]).restricted := by
  let E := (A.program []).E
  have oneGate : (A.program [stepOf g]).Preserves := by
    apply (A.program [stepOf g]).checked
    exact Bool.and_eq_true_iff.mpr ⟨checked,rfl⟩
  have gateLift : step (stepOf g) * E = E * (A.program [stepOf g]).restricted := by
    change run [stepOf g] * E = E * (A.program [stepOf g]).restricted at oneGate
    rw [run,run,Matrix.one_mul] at oneGate
    exact oneGate
  change Eᴴ * ((run A.body * step (stepOf g)) * E) = (Eᴴ * (run A.body * E)) * _
  rw [Matrix.mul_assoc (run A.body),gateLift,← Matrix.mul_assoc (run A.body),← Matrix.mul_assoc Eᴴ]

private theorem combine {d w : ℕ} (M B F Q H X : Operator w) (Z : Rect d w)
    (fair : F = B*H) (ordinary : Q = B*X) (commute : M*B = B*M)
    (half : M*(H*Z) = invSqrtTwo • (X*Z)) :
    M*(F*Z) = invSqrtTwo • (Q*Z) := by
  rw [fair,ordinary]
  calc
    M*((B*H)*Z) = (M*B)*(H*Z) := by simp only [Matrix.mul_assoc]
    _ = B*(M*(H*Z)) := by rw [commute,Matrix.mul_assoc]
    _ = invSqrtTwo • ((B*X)*Z) := by rw [half,Matrix.mul_smul,Matrix.mul_assoc]

theorem projected_forward :
    A.fairC.M * A.fairC.forward = invSqrtTwo • A.sourceC.forward := by
  have fair : A.fairC.forward = A.physical.restricted * A.fairC.Z := by
    unfold Circuit.forward Circuit.U
    rfl
  have ordinary : A.sourceC.forward = A.ordinary.restricted * A.sourceC.Z := by
    unfold Circuit.forward Circuit.U
    rfl
  have zero : A.sourceC.Z = A.fairC.Z := by
    unfold Circuit.Z
    rfl
  rw [fair,ordinary,zero]
  have h := A.restricted_cons (.h A.flag) (A.check_gate (.h A.flag) rfl)
  have x := A.restricted_cons (.x A.flag) (A.check_gate (.x A.flag) rfl)
  exact combine (d := A.memory) (w := A.work)
    A.fairC.M (A.program A.body).restricted A.physical.restricted A.ordinary.restricted
    (A.program [stepOf (.h A.flag)]).restricted (A.program [stepOf (.x A.flag)]).restricted A.fairC.Z
    h x A.body_commutes A.balanced_column

/-- Apply the verifier's finite unitary to its input and blank workspace,
with the input flag set to one, and discard the workspace. -/
@[reducible] def channel : Instrument Unit A.memory where
  rank _ := A.sourceC.finish.rank
  kraus _ j := A.sourceC.finish.kraus j * A.sourceC.forward
  complete := by
    simp only [Fintype.sum_unique,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc (A.sourceC.finish.kraus _)ᴴ,← Matrix.sum_mul]
    rw [A.sourceC.finish.complete,Matrix.one_mul,OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul]

theorem matched_scale (j : Fin A.fairC.finish.rank) :
    KrausEquality.matchedKraus A.fairC j = invSqrtTwo • A.channel.kraus () j := by
  rw [KrausEquality.matchedKraus,A.projected_forward,Matrix.mul_smul]

theorem matched (ρ : Operator A.memory) :
    KrausEquality.privateAction (KrausEquality.matchedKraus A.fairC) ρ =
      (1/2 : ℝ) • KrausEquality.privateAction (A.channel.kraus ()) ρ := by
  change (∑ j, KrausEquality.matchedKraus A.fairC j * ρ *
    (KrausEquality.matchedKraus A.fairC j)ᴴ) = (1/2 : ℝ) • (∑ j,
      A.channel.kraus () j * ρ * (A.channel.kraus () j)ᴴ)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [A.matched_scale,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,OwfCommit.VerifierScopeWitness.coefficient]
  ext a b : 1
  simp [Matrix.smul_apply,Complex.real_smul]

end
end Code
end OwfCommit.OperationalVerifierChannel
