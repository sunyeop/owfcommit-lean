import V19AdaptiveVerifierProgram

/-! The finite verifier tables use a security-parameter clock even when
the simulator's clock takes the full round size. An addressed verifier
block must name the entire retained width in unary before its gates. -/
namespace OwfCommit.V19AdaptiveCompilerScope

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol Matrix
open V19AdaptiveVerifierProgram V19AdaptiveVerifierQuery V19FiniteGateSet
open scoped Classical Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem load_retained_width (A : Program) (q : Query) {W : V19SharedOpening.Word q.round.d q.round.d}
    (loaded : load A q = some W) : Nat.clog 2 q.round.d ≤ A.gates.fuel q.round.n := by
  unfold load V19SharedOpeningProgram.adaptive at loaded
  cases ran : A.gates.run q.round.n q.encode with
  | none => simp [ran] at loaded
  | some out =>
    cases parsed : V19GateStream.decode out.output with
    | none => simp [ran,parsed] at loaded
    | some b =>
      by_cases dim : 2^Nat.clog 2 q.round.d = q.round.d
      · by_cases fit : Nat.clog 2 q.round.d ≤ b.qubits
        · have width := V19GateStream.decode_size parsed
          have bound := A.gates.run_bounds ran
          unfold V19GateStream.Block.size at width
          omega
        · simp [ran,parsed,dim,fit] at loaded
      · simp [ran,dim] at loaded

theorem load_refuses_large_memory (A : Program) (q : Query)
    (large : A.gates.fuel q.round.n < Nat.clog 2 q.round.d) : load A q = none := by
  cases loaded : load A q with
  | none => rfl
  | some W => exact (large.not_ge (load_retained_width A q loaded)).elim

theorem channels_at_large_memory (A : Program) (q : Query)
    (large : A.gates.fuel q.round.n < Nat.clog 2 q.round.d)
    {r : ℕ} (ρ : JointOperator q.round.d r) :
    (reply A q).branch none ρ = ρ ∧ (challenge A q).branch none ρ = ρ ∧
      (terminal A q).branch () ρ = ρ :=
  refused A q (load_refuses_large_memory A q large) ρ

/-- A counterexample width for a given pair of tables is itself polynomial
in the security parameter. All graphs and all round indices are allowed. -/
def probeWidth (A : Program) (n : ℕ) : ℕ := A.gates.fuel n + 1

theorem probeWidth_polynomial (A : Program) : HonestArgumentCost.Polynomial (probeWidth A) := by
  refine ⟨A.gates.coefficient + 1,A.gates.degree,fun n => ?_⟩
  simp only [probeWidth,V19UniformWordMachine.Machine.fuel,Nat.add_mul,one_mul]
  have positive : 0 < (n+1)^A.gates.degree := by positivity
  omega

def probe (A : Program) {n h : ℕ} (graph : Graph h)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) : Round :=
  ⟨n,h,graph,2^probeWidth A n,i⟩

theorem probe_refuses (A : Program) {n h : ℕ} (graph : Graph h)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) (hist : History h) (phase : Phase) :
    load A (request (probe A graph i) hist phase) = none := by
  apply load_refuses_large_memory
  change A.gates.fuel n < Nat.clog 2 (2^probeWidth A n)
  rw [Nat.clog_pow _ _ Nat.one_lt_two]
  exact Nat.lt_succ_self _

/-- A verifier may abort and apply one addressed X gate to its retained
register. The same instruction works at every positive width. -/
def flip (w : ℕ) (positive : 0 < w) : Instrument Unit (2^w) where
  rank _ := 1
  kraus _ _ := (Local.denote (.x ⟨0,positive⟩)).val
  complete := by
    simp only [Fintype.sum_unique]
    exact Unitary.coe_star_mul_self (Local.denote (.x ⟨0,positive⟩))

def blank (w : ℕ) : Fin (2^w) × Fin 1 := (basis w (fun _ => false),0)

def blankState (w : ℕ) : JointOperator (2^w) 1 := Matrix.single (blank w) (blank w) 1

theorem flip_blank_entry (w : ℕ) (positive : 0 < w) :
    ((flip w positive).branch () (blankState w)) (blank w) (blank w) = 0 := by
  let x := (Local.denote (.x (⟨0,positive⟩ : Fin w))).val
  let K := extendReference (2^w) 1 x
  have xzero : x (blank w).1 (blank w).1 = 0 := by
    unfold x blank
    rw [x_entry,ite_eq_right]
    intro equal
    have bit := congrFun equal (⟨0,positive⟩ : Fin w)
    simp at bit
  have zero : K (blank w) (blank w) = 0 := by
    change (x ⊗ₖ (1 : Operator 1)) (blank w) (blank w) = 0
    simp [xzero]
  change (∑ _ : Fin 1, K * blankState w * Kᴴ) (blank w) (blank w) = 0
  rw [Fintype.sum_unique]
  have row (j : Fin (2^w) × Fin 1) : (K * blankState w) (blank w) j = 0 := by
    by_cases same : j = blank w
    · subst j
      rw [blankState,Matrix.mul_single_apply_same,zero,mul_one]
    · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ same _
  rw [Matrix.mul_apply]
  simp only [row,zero_mul,Finset.sum_const_zero]

theorem abort_cannot_flip (A : Program) {n h : ℕ} (graph : Graph h)
    (i : Fin (SequentialSoundness.logSquaredRounds n)) (hist : History h) :
    let w := probeWidth A n
    let q := request (probe A graph i) hist .abort
    ((terminal A q).branch () (blankState w)) (blank w) (blank w) = 1 ∧
    ((flip w (Nat.zero_lt_succ _)).branch () (blankState w)) (blank w) (blank w) = 0 := by
  dsimp only
  have unchanged := (refused A _ (probe_refuses A graph i hist .abort) (blankState (probeWidth A n))).2.2
  refine ⟨?_, flip_blank_entry _ _⟩
  rw [unchanged]
  simp [blankState]

end
end OwfCommit.V19AdaptiveCompilerScope
