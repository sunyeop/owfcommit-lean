import OwfCommit.Circuits.AdaptiveControl.AdaptivePathRegister
import OwfCommit.Circuits.AdaptiveControl.AdaptivePathLayout
import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierTree

/-! Bound the number of qubits used to retain a fine path of the adaptive
matched verifier. Verifier words, fair samples, and mismatch reset are
charged to the widths of their own basis labels. -/
namespace OwfCommit.AdaptiveMatchedWidth

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess MatrixSessionHybrid
open AdaptiveVerifierProgram AdaptiveVerifierQuery AdaptiveVerifierTree AdaptivePath
open HonestArgumentCost (Polynomial)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem replyCall_bits (A : Program) (q : Query) :
    (replyCall A q).bits ≤ A.gates.fuel q.round.n := by
  cases ready : load A q with
  | none => simp [replyCall,ready]
  | some W =>
    rw [replyCall,ready]
    refine (Tree.bits_step_le _ _ 0 (fun _ => by simp)).trans ?_
    simpa [Nat.clog_pow _ _ Nat.one_lt_two] using (Nat.le_add_right _ _).trans (load_size A q ready)

private theorem challengeCall_bits (A : Program) (q : Query) :
    (challengeCall A q).bits ≤ A.gates.fuel q.round.n := by
  cases ready : load A q with
  | none => simp [challengeCall,ready]
  | some W =>
    rw [challengeCall,ready]
    refine (Tree.bits_step_le _ _ 0 (fun _ => by simp)).trans ?_
    simpa [Nat.clog_pow _ _ Nat.one_lt_two] using (Nat.le_add_right _ _).trans (load_size A q ready)

private theorem terminalCall_bits (A : Program) (q : Query) :
    (terminalCall A q).bits ≤ A.gates.fuel q.round.n := by
  cases ready : load A q with
  | none => simp [terminalCall,ready]
  | some W =>
    rw [terminalCall,ready]
    refine (Tree.bits_step_le _ _ 0 (fun _ => by simp)).trans ?_
    simpa [Nat.clog_pow _ _ Nat.one_lt_two] using (Nat.le_add_right _ _).trans (load_size A q ready)

section Round

variable (A : Program) (P : BitProtocol) (J : Round)
local notation "cap" => A.gates.fuel J.n
local notation "coins" => P.senderCoins J.n
local notation "turns" => P.rounds J.n
local notation "SessionBits" => turns*cap+coins
local notation "TerminalBits" => 2*cap+Nat.clog 2 J.d
local notation "TrialBits" => entries J.h*SessionBits+TerminalBits

private theorem taped_bits {Ω : Type} (hist : History J.h) (edge : Fin (entries J.h)) (bit : Bool)
    (tape : Bits coins) (k : ℕ) (current : Transcript)
    (next : PublicTrace (↥(alphabet A J.n)) k → Tree Ω J.d) (extra : ℕ)
    (bound : ∀ t, (next t).bits ≤ extra) :
    (taped A P J hist edge bit tape k current next).bits ≤ k*cap+extra := by
  induction k generalizing current with
  | zero => simpa [taped] using bound ()
  | succ k ih =>
    rw [taped]
    refine (Tree.bits_bind_le _ _ (k*cap+extra) (fun answer => ?_)).trans ?_
    · cases answer with
      | none => exact (bound _).trans (Nat.le_add_left _ _)
      | some r => exact ih _ _ (fun _ => bound _)
    · have first := replyCall_bits A (request J hist (.reply edge.val current (P.send J.n bit tape current)))
      rw [Nat.succ_mul k]
      change (replyCall A (request J hist (.reply edge.val current (P.send J.n bit tape current)))).bits
        + (k*cap+extra) ≤ _
      exact (Nat.add_le_add_right first _).trans_eq (by ac_rfl)

private theorem session_bits {Ω : Type} (hist : History J.h) (edge : Fin (entries J.h)) (bit : Bool)
    (tape : Option (Bits coins)) (next : PublicTrace (↥(alphabet A J.n)) turns → Tree Ω J.d)
    (extra : ℕ) (bound : ∀ t, (next t).bits ≤ extra) :
    (session A P J hist edge bit tape next).bits ≤ SessionBits+extra := by
  cases tape with
  | some s =>
    exact (taped_bits A P J hist edge bit s turns [] next extra bound).trans (by omega)
  | none =>
    rw [session]
    refine (Tree.bits_bind_le _ _ (turns*cap+extra)
      (fun s => taped_bits A P J hist edge bit s turns [] next extra bound)).trans ?_
    exact (Nat.add_le_add_right (AdaptiveFairDraw.bits_bits_le J.d coins) _).trans_eq (by ac_rfl)

private theorem protocol_bits {Ω : Type} (matrixBits : Fin (entries J.h) → Bool)
    (retained : Fin (entries J.h) → Option (Bits coins)) (edges : List (Fin (entries J.h)))
    (hist : Context J) (finish : Context J → Tree Ω J.d) (extra : ℕ)
    (bound : ∀ t, (finish t).bits ≤ extra) :
    (protocol A P J matrixBits retained edges hist finish).bits ≤ edges.length*SessionBits+extra := by
  induction edges generalizing hist with
  | nil => simpa [protocol] using bound hist
  | cons edge rest ih =>
    rw [protocol]
    refine (session_bits A P J _ _ _ _ _ (rest.length*SessionBits+extra) (fun trace => ?_)).trans ?_
    · dsimp only
      split
      · exact (bound _).trans (Nat.le_add_left _ _)
      · exact ih _
    · rw [List.length_cons,Nat.succ_mul rest.length]
      exact (by ac_rfl : SessionBits+(rest.length*SessionBits+extra) =
        rest.length*SessionBits+SessionBits+extra).le

private theorem marked_bits {Ω : Type} {d : ℕ} (T : Tree Unit d) (out : Ω) :
    (marked T out).bits ≤ T.bits := by
  simpa [marked] using Tree.bits_bind_le T (fun _ => Tree.leaf out) 0 (fun _ => by simp)

private theorem closeRound_bits (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : Context J) :
    (closeRound A P J guess C tapes hist).bits ≤ TerminalBits := by
  have endWord (phase : Phase) (result : Bool) :
      (marked (terminalCall A (request J hist.1 phase)) result).bits ≤ cap :=
    (marked_bits _ _).trans (terminalCall_bits A _)
  have failed : (marked (failureCall J.d) false).bits ≤ Nat.clog 2 J.d :=
    (marked_bits _ _).trans (by
      rw [failureCall]
      exact (Tree.bits_step_le _ _ 0 (fun _ => by simp)).trans_eq (Nat.add_zero _))
  cases stopped : hist.2
  · simp only [closeRound,stopped,Bool.false_eq_true,ite_false]
    refine (Tree.bits_bind_le _ _ (cap+Nat.clog 2 J.d) (fun report => ?_)).trans ?_
    · rcases guess with _ | π <;> rcases report with _ | b
      all_goals try cases b
      all_goals first
        | exact (endWord _ _).trans (Nat.le_add_right _ _)
        | exact failed.trans (Nat.le_add_left _ _)
    · have challenge : (challengeCall A (request J hist.1 .challenge)).bits ≤ cap :=
        challengeCall_bits A (request J hist.1 .challenge)
      exact (Nat.add_le_add_right challenge _).trans_eq (by omega)
  · simpa only [closeRound,stopped,ite_true] using (endWord .abort guess.isSome).trans
      (show cap ≤ TerminalBits by omega)

private theorem trial_bits (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (graph : Graph J.h) :
    (trial A P J guess C tapes graph).bits ≤ TrialBits := by
  unfold trial
  exact (protocol_bits A P J _ _ _ _ _ TerminalBits (closeRound_bits A P J guess C tapes)).trans_eq
    (by rw [List.length_finRange])

private theorem trialAtPermutation_bits (guess : Bool) (π : Relabeling J.h) :
    (trialAtPermutation A P J guess π).bits ≤ entries J.h*coins+TrialBits := by
  rw [trialAtPermutation]
  refine (Tree.bits_bind_le _ _ TrialBits (fun tapes => ?_)).trans ?_
  · split <;> exact trial_bits A P J _ _ _ _
  · exact Nat.add_le_add_right (AdaptiveFairDraw.vector_bits_le P J.n J.h J.d) _

private theorem branchTree_bits (guess : Bool) :
    (branchTree A P J guess).bits ≤ J.n*Nat.clog 2 J.h.factorial+(entries J.h*coins+TrialBits) := by
  rw [branchTree]
  exact (Tree.bits_bind_le _ _ _ (trialAtPermutation_bits A P J guess)).trans
    (Nat.add_le_add_right (AdaptiveFairDraw.permutation_bits_le J.h J.d J.n) _)

/-- At most one top-level guess bit, one rank word per permutation trial,
two tapes per edge, the scheduled verifier calls, and one mismatch reset. -/
def budget (A : Program) (P : BitProtocol) (n h d : ℕ) : ℕ :=
  1 + n*Nat.clog 2 h.factorial + 2*entries h*P.senderCoins n +
    AdaptivePathRegister.verifierCalls P n h * A.gates.fuel n + Nat.clog 2 d

theorem matchedTree_bits : (matchedTree A P J).bits ≤ budget A P J.n J.h J.d := by
  rw [matchedTree]
  refine (Tree.bits_bind_le _ _ _ (branchTree_bits A P J)).trans ?_
  refine (Nat.add_le_add_right (AdaptiveFairDraw.bit_bits_le J.d) _).trans_eq ?_
  rw [budget,AdaptivePathRegister.verifierCalls]
  ring

/-- Put the actual matched tree's full fine record in the fixed budgeted
register. This also retains the sample choices before the verifier calls. -/
def matchedAddress : (matchedTree A P J).Path ↪ Fin (2^budget A P J.n J.h J.d) :=
  (matchedTree A P J).address.trans
    (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (matchedTree_bits A P J)))

end Round

open private OwfCommit.NPUniformCosts.poly_const OwfCommit.NPUniformCosts.poly_add
  OwfCommit.NPUniformCosts.poly_mul OwfCommit.NPUniformCosts.poly_pow
  OwfCommit.NPUniformCosts.poly_le from OwfCommit.Arguments.Provers.UniformCosts

local notation "polyConst" => OwfCommit.NPUniformCosts.poly_const
local notation "polyAdd" => OwfCommit.NPUniformCosts.poly_add
local notation "polyMul" => OwfCommit.NPUniformCosts.poly_mul
local notation "polyPow" => OwfCommit.NPUniformCosts.poly_pow
local notation "polyLe" => OwfCommit.NPUniformCosts.poly_le

theorem budget_polynomial (A : Program) (P : BitProtocol) {h d : ℕ → ℕ}
    (vertices : Polynomial h) (privateBits : Polynomial (fun n => Nat.clog 2 (d n)))
    (rounds : Polynomial P.rounds) (senderCoins : Polynomial P.senderCoins) :
    Polynomial (fun n => budget A P n (h n) (d n)) := by
  have parameter : Polynomial id := ⟨1,1,fun n => by simp⟩
  have permutation : Polynomial (fun n => n*Nat.clog 2 (h n).factorial) :=
    polyLe (polyMul parameter (polyPow vertices 2)) (fun n => PermutationDecoder.bits_bound (h n) n)
  have edges : Polynomial (fun n => entries (h n)) :=
    polyLe (polyPow vertices 2) (fun n => (ProtocolCost.edgeOrder_length (h n)).le.trans (ProtocolCost.card_edges_le _))
  have gate : Polynomial A.gates.fuel := ⟨A.gates.coefficient,A.gates.degree,fun _ => le_rfl⟩
  have coins := polyMul (polyMul (polyConst 2) edges) senderCoins
  exact polyAdd (polyAdd (polyAdd (polyAdd (polyConst 1) permutation) coins)
    (polyMul (AdaptivePathRegister.verifierCalls_polynomial P vertices rounds) gate)) privateBits

open private OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial from OwfCommit.Arguments.HonestArgumentCost

theorem protocol_workspace_polynomial {K : ArgumentReduction.ReductionModel} {R : ArgumentReduction.Relation}
    {F : NativeTargetHash.Family} {d : ℕ → ℕ} (D : ArgumentReduction.WitnessPreservingReduction K R)
    (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (A : Program)
    (statement : ℕ → Message) (statementBits : Polynomial (fun n => (statement n).length))
    (memory : ℕ → ℕ) (privateBits : Polynomial (fun n => Nat.clog 2 (memory n)))
    (hash : Polynomial F.input) (image : Polynomial d) :
    Polynomial (fun n => budget A (PublicTheorem.protocol key f) n (D.target n (statement n)).vertices (memory n)) := by
  obtain ⟨rounds,senderCoins⟩ := OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial key f hash image
  exact budget_polynomial A _ (D.target_polynomial statement statementBits) privateBits rounds senderCoins

open private OwfCommit.GuessCircuitCost.PolynomialOn OwfCommit.GuessCircuitCost.PolynomialOn.mono
  OwfCommit.GuessCircuitCost.PolynomialOn.constant OwfCommit.GuessCircuitCost.PolynomialOn.self
  OwfCommit.GuessCircuitCost.PolynomialOn.add OwfCommit.GuessCircuitCost.PolynomialOn.mul
  from OwfCommit.Binding.GuessCircuitCost

local notation "on" => OwfCommit.GuessCircuitCost.PolynomialOn
local notation "onMono" => OwfCommit.GuessCircuitCost.PolynomialOn.mono
local notation "onConst" => OwfCommit.GuessCircuitCost.PolynomialOn.constant
local notation "onSelf" => OwfCommit.GuessCircuitCost.PolynomialOn.self
local notation "onAdd" => OwfCommit.GuessCircuitCost.PolynomialOn.add
local notation "onMul" => OwfCommit.GuessCircuitCost.PolynomialOn.mul

/-- The matched path layout grows polynomially in the public round size,
including its private dimension only through the binary width. -/
theorem budget_round_polynomial (A : Program) (P : BitProtocol)
    (rounds : Polynomial P.rounds) (senderCoins : Polynomial P.senderCoins) :
    ∃ c k : ℕ, ∀ J : Round, budget A P J.n J.h J.d+1 ≤ c*(J.size+1)^k := by
  let size (J : Round) := J.size+1
  have positive (J : Round) : 1 ≤ size J := Nat.succ_le_succ (Nat.zero_le _)
  have security (J : Round) : J.n+1 ≤ size J := by unfold size Round.size SimulatorCost.size; omega
  have lift {clock : ℕ → ℕ} (polynomial : Polynomial clock) : on size (fun J => clock J.n) := by
    obtain ⟨c,k,bound⟩ := polynomial
    exact ⟨c,k,fun J => (bound J.n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (security J) _))⟩
  have length : on size (fun J => J.n) :=
    onMono (onSelf size) (fun J => (show J.n ≤ J.n+1 by omega).trans (security J))
  have vertices : on size (fun J => J.h) := onMono (onSelf size) (by intro J; unfold size Round.size SimulatorCost.size; omega)
  have memory : on size (fun J => Nat.clog 2 J.d) := onMono (onSelf size) (by
    intro J
    unfold size Round.size SimulatorCost.size
    omega)
  have square : on size (fun J => J.h^2) := by simpa only [pow_two] using onMul vertices vertices
  have permutation : on size (fun J => J.n*Nat.clog 2 J.h.factorial) :=
    onMono (onMul length square) (fun J => PermutationDecoder.bits_bound J.h J.n)
  have edges : on size (fun J => entries J.h) :=
    onMono square (fun J => (ProtocolCost.edgeOrder_length J.h).le.trans (ProtocolCost.card_edges_le _))
  have gate : on size (fun J => A.gates.fuel J.n) := lift ⟨A.gates.coefficient,A.gates.degree,fun _ => le_rfl⟩
  have calls : on size (fun J => AdaptivePathRegister.verifierCalls P J.n J.h) :=
    onAdd positive (onMul edges (lift rounds)) (onConst size 2)
  have coins := onMul (onMul (onConst size 2) edges) (lift senderCoins)
  exact onAdd positive (onAdd positive (onAdd positive (onAdd positive (onAdd positive
    (onConst size 1) permutation) coins) (onMul calls gate)) memory) (onConst size 1)

end
end OwfCommit.AdaptiveMatchedWidth
