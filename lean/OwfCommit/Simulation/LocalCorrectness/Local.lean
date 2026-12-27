import OwfCommit.Circuits.AdaptiveControl.AdaptiveRoundCompilation

/-! All nodes of the actual adaptive verifier tree, even below an unreachable
prefix, are normalized. This lets us instantiate the per-call certificate
with the native operators and a local perturbation of exactly zero. -/
namespace OwfCommit.LocalSimulation
open ClassicalInteraction GuessCircuitCost HamiltonianProtocol Matrix MatrixGuess MatrixSessionHybrid
open AdaptiveVerifierProgram AdaptiveVerifierQuery AdaptiveVerifierTree AdaptivePath
open MatchedKrausError
open scoped Classical Matrix.Norms.L2Operator

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.MatchedKrausError.gram from OwfCommit.Simulation.MatchedKrausError
open private OwfCommit.MeasuredGateError.norm_gram from OwfCommit.Circuits.Realization.MeasuredGateError

section Trees
variable {d : ℕ} {Ω Ξ : Type}

/-- Each call is trace preserving when its fresh outcome register is discarded. -/
def LocalIsometries : Tree Ω d → Prop
  | .leaf _ => True
  | .step K next => (∑ i, (K i)ᴴ * K i) = 1 ∧ ∀ i, LocalIsometries (next i)

theorem bind_local {T : Tree Ω d} {f : Ω → Tree Ξ d}
    (first : LocalIsometries T) (rest : ∀ o, LocalIsometries (f o)) :
    LocalIsometries (T.bind f) := by
  induction T with
  | leaf o => exact rest o
  | step K next ih => exact ⟨first.1,fun i => ih i (first.2 i)⟩

/-- The sum includes all fine paths, including failures and aborted sessions. -/
theorem product_complete {T : Tree Ω d} (localIso : LocalIsometries T) :
    ∑ p : T.Path, (T.product p)ᴴ * T.product p = 1 := by
  induction T with
  | leaf o =>
    change (∑ _ : Unit, (1 : Operator d)ᴴ * 1) = 1
    simp
  | @step m K next ih =>
    change (∑ p : (i : Fin m) × (next i).Path, _) = 1
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ localIso.1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Tree.product,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc ((next i).product _)ᴴ,← Matrix.sum_mul]
    rw [ih i (localIso.2 i),Matrix.one_mul]

def nativeCalls : (T : Tree Ω d) → T.Replacement
  | .leaf _ => ()
  | .step K next => (K,fun i => nativeCalls (next i))

theorem native_product (T : Tree Ω d) (p : T.Path) :
    T.replaced (nativeCalls T) p = T.product p := by
  induction T with
  | leaf o => rfl
  | step K next ih =>
    rcases p with ⟨i,q⟩
    exact congrArg (fun M => M * K i) (ih i q)

theorem native_selected (T : Tree Ω d) (z : Ω) :
    T.selectedReplacement (nativeCalls T) z = T.selected z := by
  funext p
  simp only [Tree.selectedReplacement,Tree.selected,native_product]

theorem native_close {T : Tree Ω d} (localIso : LocalIsometries T) :
    T.Close (nativeCalls T) 0 := by
  induction T with
  | leaf o => exact le_rfl
  | step K next ih =>
    have contr : ‖columns K‖ ≤ 1 := OwfCommit.MeasuredGateError.norm_gram _
      ((OwfCommit.MatchedKrausError.gram K).trans localIso.1)
    exact ⟨0,0,le_rfl,le_rfl,by simp,contr,contr,by simp,fun i => ih i (localIso.2 i)⟩

end Trees

section Fair
open AdaptiveFairDraw (bit bits vector)

theorem bit_local (d : ℕ) : LocalIsometries (bit d) := by
  refine ⟨?_,fun _ => trivial⟩
  rw [finTwoEquiv.sum_comp (fun b => (OpeningFairCoins.column d b)ᴴ * OpeningFairCoins.column d b)]
  simpa only [OpeningFairCoins.instrument,Fintype.sum_unique] using
    (OpeningFairCoins.instrument d).complete

theorem bits_local (d w : ℕ) : LocalIsometries (bits d w) := by
  induction w with
  | zero => trivial
  | succ w ih =>
    rw [bits]
    exact bind_local (bit_local _) (fun _ => bind_local ih (fun _ => trivial))

theorem vector_local (P : BitProtocol) (n h d : ℕ) : LocalIsometries (vector P n h d) :=
  bind_local (bits_local _ _) (fun _ => trivial)

theorem permutation_local (h d n : ℕ) :
    LocalIsometries (AdaptiveFairDraw.permutation h d n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [AdaptiveFairDraw.permutation]
    refine bind_local (bits_local _ _) (fun tape => ?_)
    dsimp only
    split
    · trivial
    · exact ih

end Fair

private theorem slices_complete {d : ℕ} (W : SharedOpening.Word d d) :
    (∑ i, (slices W i)ᴴ * slices W i) = 1 := W.discard.complete

theorem reply_local (A : Program) (q : Query) : LocalIsometries (replyCall A q) := by
  unfold replyCall
  cases load A q with
  | none => trivial
  | some W => exact ⟨slices_complete W,fun _ => trivial⟩

theorem challenge_local (A : Program) (q : Query) : LocalIsometries (challengeCall A q) := by
  unfold challengeCall
  cases load A q with
  | none => trivial
  | some W => exact ⟨slices_complete W,fun _ => trivial⟩

theorem terminal_local (A : Program) (q : Query) : LocalIsometries (terminalCall A q) := by
  unfold terminalCall
  cases load A q with
  | none => trivial
  | some W => exact ⟨slices_complete W,fun _ => trivial⟩

theorem failure_local (d : ℕ) : LocalIsometries (failureCall d) := by
  refine ⟨?_,fun _ => trivial⟩
  simp only [Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,mul_one,Matrix.sum_single_one]

section Round
variable (A : Program) (P : BitProtocol) (J : Round)

private theorem taped_local {Ω : Type} (hist : History J.h) (edge : Fin (entries J.h)) (b : Bool)
    (tape : Bits (P.senderCoins J.n)) (k : ℕ) (current : Transcript)
    (next : PublicTrace (↥(alphabet A J.n)) k → Tree Ω J.d)
    (rest : ∀ t, LocalIsometries (next t)) :
    LocalIsometries (taped A P J hist edge b tape k current next) := by
  induction k generalizing current with
  | zero => exact rest ()
  | succ k ih =>
    rw [taped]
    refine bind_local (reply_local _ _) (fun answer => ?_)
    cases answer with
    | none => exact rest _
    | some r => exact ih _ _ (fun _ => rest _)

private theorem session_local {Ω : Type} (hist : History J.h) (edge : Fin (entries J.h)) (b : Bool)
    (tape : Option (Bits (P.senderCoins J.n)))
    (next : PublicTrace (↥(alphabet A J.n)) (P.rounds J.n) → Tree Ω J.d)
    (rest : ∀ t, LocalIsometries (next t)) :
    LocalIsometries (session A P J hist edge b tape next) := by
  cases tape with
  | some s => exact taped_local A P J hist edge b s _ [] next rest
  | none =>
    rw [session]
    exact bind_local (bits_local _ _) (fun s => taped_local A P J hist edge b s _ [] next rest)

private theorem protocol_local {Ω : Type} (matrixBits : Fin (entries J.h) → Bool)
    (retained : Fin (entries J.h) → Option (Bits (P.senderCoins J.n))) (edges : List (Fin (entries J.h)))
    (hist : Context J) (finish : Context J → Tree Ω J.d)
    (rest : ∀ t, LocalIsometries (finish t)) :
    LocalIsometries (protocol A P J matrixBits retained edges hist finish) := by
  induction edges generalizing hist with
  | nil => exact rest _
  | cons edge tail ih =>
    rw [protocol]
    refine session_local A P J _ _ _ _ _ (fun trace => ?_)
    dsimp only
    split
    · exact rest _
    · exact ih _

private theorem marked_local {d : ℕ} {T : Tree Unit d} (h : LocalIsometries T) (b : Bool) :
    LocalIsometries (marked T b) := bind_local h (fun _ => trivial)

private theorem closeRound_local (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : Context J) :
    LocalIsometries (closeRound A P J guess C tapes hist) := by
  cases stopped : hist.2
  · simp only [closeRound,stopped,Bool.false_eq_true,ite_false]
    refine bind_local (challenge_local _ _) (fun report => ?_)
    rcases guess with _ | π <;> rcases report with _ | b
    all_goals try cases b
    all_goals first
      | exact marked_local (terminal_local A _) _
      | exact marked_local (failure_local _) _
  · simpa only [closeRound,stopped,ite_true] using
      marked_local (terminal_local A (request J hist.1 .abort)) guess.isSome

private theorem trial_local (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (graph : Graph J.h) :
    LocalIsometries (trial A P J guess C tapes graph) :=
  protocol_local A P J _ _ _ _ _ (closeRound_local A P J guess C tapes)

private theorem trialAtPermutation_local (guess : Bool) (π : Relabeling J.h) :
    LocalIsometries (trialAtPermutation A P J guess π) := by
  rw [trialAtPermutation]
  refine bind_local (vector_local _ _ _ _) (fun tapes => ?_)
  split <;> exact trial_local A P J _ _ _ _

private theorem branchTree_local (guess : Bool) : LocalIsometries (branchTree A P J guess) :=
  bind_local (permutation_local _ _ _) (trialAtPermutation_local A P J guess)

theorem matchedTree_local : LocalIsometries (matchedTree A P J) :=
  bind_local (bit_local _) (branchTree_local A P J)

theorem matchedTree_exact :
    (matchedTree A P J).Close (nativeCalls (matchedTree A P J)) 0 :=
  native_close (matchedTree_local A P J)

end Round
end
end OwfCommit.LocalSimulation
