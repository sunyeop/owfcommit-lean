import OwfCommit.Arguments.Graph.HamiltonianProtocol

/-!
# Witness-preserving reductions to the graph protocol

The public program computes a graph using the statement and security parameter. A
separate computation translates each valid witness into an ordering of the vertices. The
same reduction works at every length.
-/

namespace OwfCommit.ArgumentReduction

open HamiltonianProtocol

/-- A predicate on a binary statement and a binary witness. -/
abbrev Relation := Message → Message → Prop

/-- Membership in the language determined by the relation. -/
def HasWitness (R : Relation) (x : Message) : Prop := ∃ w, R x w

/-- A public graph packaged with its vertex count. -/
structure GraphInstance where
  vertices : ℕ
  graph : Graph vertices

/-- The model assigns graph and ordering algorithms to each program and specifies their
running times. The ordering algorithm can fail on invalid inputs. -/
structure ReductionModel where
  Program : Type
  graph : Program → ℕ → Message → GraphInstance
  ordering : (p : Program) → (n : ℕ) → (x : Message) → Message →
    Option (Relabeling (graph p n x).vertices)
  graphTime : Program → ℕ → Message → ℕ
  witnessTime : Program → ℕ → Message → Message → ℕ

/-- Both algorithms run in polynomial time, and the graph has at least three vertices and
polynomial size. Every source witness yields a cycle, while existence of a target cycle
implies existence of a source witness. -/
structure WitnessPreservingReduction (M : ReductionModel) (R : Relation) where
  program : M.Program
  graphPolynomial : ∃ C d : ℕ, ∀ n x, M.graphTime program n x ≤ C * (n + x.length + 1) ^ d
  witnessPolynomial : ∃ C d : ℕ, ∀ n x w,
    M.witnessTime program n x w ≤ C * (n + x.length + w.length + 1) ^ d
  vertexBound : ∃ C d : ℕ, ∀ n x, (M.graph program n x).vertices ≤ C * (n + x.length + 1) ^ d
  enoughVertices : ∀ n x, 3 ≤ (M.graph program n x).vertices
  reflect : ∀ n x, Hamiltonian (M.graph program n x).graph → HasWitness R x
  preserve : ∀ n x w, R x w → ∃ ordering,
    M.ordering program n x w = some ordering ∧
      Contains (M.graph program n x).graph (orderedCycle ordering)

namespace WitnessPreservingReduction

variable {M : ReductionModel} {R : Relation}

def target (D : WitnessPreservingReduction M R) (n : ℕ) (x : Message) :
    GraphInstance := M.graph D.program n x

def translate (D : WitnessPreservingReduction M R) (n : ℕ) (x w : Message) :
    Option (Relabeling (D.target n x).vertices) := M.ordering D.program n x w

/-- The translator succeeds on every valid pair and its ordering gives a cycle contained in
the target graph. -/
theorem translate_valid (D : WitnessPreservingReduction M R) (n : ℕ) {x w : Message}
    (hw : R x w) : ∃ order, D.translate n x w = some order ∧
      IsCycle (orderedCycle order) ∧ Contains (D.target n x).graph (orderedCycle order) := by
  obtain ⟨order, ht, hc⟩ := D.preserve n x w hw
  exact ⟨order, ht, orderedCycle_isCycle (D.enoughVertices n x) order, hc⟩

/-- At every security parameter the target graph is Hamiltonian precisely when the source
statement has a witness. -/
theorem target_hamiltonian_iff (D : WitnessPreservingReduction M R) (n : ℕ) (x : Message) :
    Hamiltonian (D.target n x).graph ↔ HasWitness R x := by
  refine ⟨D.reflect n x, fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨order, _, hv, hc⟩ := D.translate_valid n hw
  exact ⟨orderedCycle order, hv, hc⟩

theorem false_target (D : WitnessPreservingReduction M R) (n : ℕ) {x : Message}
    (hx : ¬ HasWitness R x) : ¬ Hamiltonian (D.target n x).graph :=
  fun hg => hx ((D.target_hamiltonian_iff n x).mp hg)

/-- The same polynomial bounds the graph size of every public string within
the given length bound. -/
theorem target_polynomial_on_bound (D : WitnessPreservingReduction M R) (C d : ℕ) :
    ∃ A a : ℕ, ∀ n x, x.length ≤ C * (n + 1) ^ d →
      (D.target n x).vertices ≤ A * (n + 1) ^ a := by
  obtain ⟨A, a, hA⟩ := D.vertexBound
  let b := max 1 d
  refine ⟨A * (C+1)^a, b*a, fun n x hx => ?_⟩
  have hbase : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h1 : n + 1 ≤ (n + 1)^b := by
    simpa only [pow_one] using Nat.pow_le_pow_right hbase (le_max_left 1 d)
  have h2 : (n + 1)^d ≤ (n + 1)^b :=
    Nat.pow_le_pow_right hbase (le_max_right 1 d)
  have he : n + x.length + 1 ≤ (C+1)*(n+1)^b := calc
    _ = (n+1) + x.length := by omega
    _ ≤ (n+1)^b + C * (n+1)^b :=
      add_le_add h1 (hx.trans (Nat.mul_le_mul_left C h2))
    _ = _ := by ring
  calc
    _ ≤ A * (n + x.length + 1)^a := hA n x
    _ ≤ A * ((C+1) * (n+1)^b)^a := Nat.mul_le_mul_left A (Nat.pow_le_pow_left he a)
    _ = _ := by rw [mul_pow, pow_mul, mul_assoc]

/-- A family of polynomial-size public strings has polynomial-size reduced graphs. -/
theorem target_polynomial (D : WitnessPreservingReduction M R) (input : ℕ → Message)
    (size : ∃ C d : ℕ, ∀ n, (input n).length ≤ C * (n + 1) ^ d) :
    ∃ C d : ℕ, ∀ n, (D.target n (input n)).vertices ≤ C * (n + 1) ^ d := by
  obtain ⟨C, d, hx⟩ := size
  obtain ⟨A, a, hA⟩ := D.target_polynomial_on_bound C d
  exact ⟨A, a, fun n => hA n (input n) (hx n)⟩

/-- The challenge-one sampler needs only the public graph size. Its edge-set
distribution agrees exactly with the honest relabeling of the translated witness. -/
theorem cycleLaw (D : WitnessPreservingReduction M R) (n : ℕ) {x w : Message}
    (hw : R x w) : ∃ order, D.translate n x w = some order ∧
      Contains (D.target n x).graph (orderedCycle order) ∧
      (PMF.uniformOfFintype (Relabeling (D.target n x).vertices)).map
          (fun π => relabelCycle π (orderedCycle order)) =
        (PMF.uniformOfFintype (Relabeling (D.target n x).vertices)).map
          (fun π => orderedCycle π) := by
  obtain ⟨order, ht, _, hc⟩ := D.translate_valid n hw
  exact ⟨order, ht, hc, orderedWitness_uniformCoupling order⟩

end WitnessPreservingReduction

variable {h : ℕ}

structure RoundRecord (h : ℕ) where
  commitments : Commitments h
  challenge : Bool
  response : Option (Response h)

def RoundRecord.accepts (record : RoundRecord h) (P : BitProtocol) (n : ℕ)
    (G : Graph h) : Bool :=
  check P n G record.commitments record.challenge record.response

/-- Every round has its own graph relabeling and fresh tapes per edge. The
completeness proof applies to each fixed array of tapes and challenges. -/
structure RoundTapes (P : BitProtocol) (n h : ℕ) where
  permutation : Relabeling h
  sender : Edge h → Bits (P.senderCoins n)
  receiver : Edge h → Bits (P.receiverCoins n)

def honestRound (P : BitProtocol) (n : ℕ) (G : Graph h) (C : Cycle h)
    (tapes : RoundTapes P n h) (challenge : Bool) : RoundRecord h where
  commitments := honestCommit P n G tapes.permutation tapes.sender tapes.receiver
  challenge := challenge
  response := some (if challenge then
    .cycle (honestCycleResponse P n G tapes.permutation C tapes.sender tapes.receiver)
    else .full (honestFullResponse P n G tapes.permutation tapes.sender tapes.receiver))

theorem honestRound_accepts (P : BitProtocol) (correct : PerfectlyCorrect P) (n : ℕ)
    {G : Graph h} {C : Cycle h} (hc : IsCycle C) (hw : Contains G C)
    (tapes : RoundTapes P n h) (challenge : Bool) :
    (honestRound P n G C tapes challenge).accepts P n G = true := by
  have H := perfectCompleteness P correct n hc hw tapes.permutation tapes.sender tapes.receiver
  cases challenge
  · exact H.1
  · exact H.2

def repeatedCheck (P : BitProtocol) (n : ℕ) (G : Graph h) {rounds : ℕ}
    (record : Option (Fin rounds → RoundRecord h)) : Bool :=
  record.elim false fun log => decide (∀ i, (log i).accepts P n G = true)

namespace WitnessPreservingReduction

variable {M : ReductionModel} {R : Relation}

/-- Execute the typed honest graph response on every repetition using the
translated witness and the supplied tapes and challenges. -/
def repeatedRun (D : WitnessPreservingReduction M R) (P : BitProtocol) (n : ℕ)
    (x w : Message) {rounds : ℕ} (tapes : Fin rounds → RoundTapes P n (D.target n x).vertices)
    (challenges : Fin rounds → Bool) : Option (Fin rounds → RoundRecord (D.target n x).vertices) :=
  (D.translate n x w).map fun order => fun i =>
    honestRound P n (D.target n x).graph (orderedCycle order) (tapes i) (challenges i)

theorem repeated_perfectCompleteness (D : WitnessPreservingReduction M R)
    (P : BitProtocol) (correct : PerfectlyCorrect P) (n : ℕ) {x w : Message}
    (hw : R x w) {rounds : ℕ} (tapes : Fin rounds → RoundTapes P n (D.target n x).vertices)
    (challenges : Fin rounds → Bool) :
    repeatedCheck P n (D.target n x).graph (D.repeatedRun P n x w tapes challenges) = true := by
  obtain ⟨order, ht, hc, hcontained⟩ := D.translate_valid n hw
  simp only [repeatedRun, ht, Option.map_some, repeatedCheck, Option.elim_some]
  exact decide_eq_true fun i => honestRound_accepts P correct n hc hcontained (tapes i) (challenges i)

theorem false_input_oppositeOpenings (D : WitnessPreservingReduction M R)
    (P : BitProtocol) (n : ℕ) {x : Message} (hx : ¬ HasWitness R x)
    (t : Commitments (D.target n x).vertices) (full : FullResponse (D.target n x).vertices)
    (cycle : CycleResponse (D.target n x).vertices)
    (hfull : checkFull P n (D.target n x).graph t full = true)
    (hcycle : checkCycle P n t cycle = true) :
    ∃ e : ↥cycle.cycle, relabelGraph full.π (D.target n x).graph e.val = false ∧
      P.verify n (t e.val) false (full.witness e.val) = true ∧
      P.verify n (t e.val) true (cycle.witness e) = true :=
  oppositeOpenings_of_jointAcceptance P n (D.false_target n hx) t full cycle hfull hcycle

end WitnessPreservingReduction

end OwfCommit.ArgumentReduction
