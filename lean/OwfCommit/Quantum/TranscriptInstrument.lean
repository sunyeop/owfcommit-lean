import OwfCommit.Quantum.InstrumentComposition
import OwfCommit.Simulation.MatrixSessionHybrid

/-!
# An instrument for adaptive commitment transcripts

Each commitment follows the public history and uses a retained sender tape or fresh coins. A
linear test that agrees with the terminal score reproduces the score of the entire adaptive
plan. The compiled instrument acts only on the private register.
-/
namespace OwfCommit.TranscriptInstrument

open ClassicalInteraction InstrumentComposition MatrixSessionHybrid

noncomputable section

variable {Ω : Type} [Fintype Ω] {d r : ℕ}

/-- Execute one commitment on a specified sender tape. At every outcome continue with the
    transcript read so far, including the last sender message when the receiver aborts. -/
private def taped (P : BitProtocol) (n : ℕ) (S : Step d) (b : Bool) (s : Bits (P.senderCoins n)) :
    (k : ℕ) → Transcript →
    (PublicTrace (↥S.messages) k → Instrument Ω d) → Instrument Ω d
  | 0, _, next => next ()
  | k + 1, history, next =>
    let m := P.send n b s history
    thenBranch (S.instrument history m) fun c =>
      match c with
      | none => next (m, none)
      | some reply => taped P n S b s k (history ++ [(m, reply.val)])
          (fun rest => next (m, some (reply, rest)))

private theorem taped_branch (P : BitProtocol) (n : ℕ) (S : Step d) (b : Bool)
    (s : Bits (P.senderCoins n)) (init : Density d r) (k : ℕ) (history : Transcript)
    (next : PublicTrace (↥S.messages) k → Instrument Ω d) (z : Ω) (ρ : JointOperator d r) :
    (taped P n S b s k history next).branch z ρ =
      ∑ path : ReplyPath (↥S.messages) k,
        let trace := replay P (S.receiver init) n b s k history path
        (next trace).branch z ((S.receiver init).runBranch k history trace ρ) := by
  induction k generalizing history ρ with
  | zero =>
    change (next ()).branch z ρ = ∑ _ : Unit, (next ()).branch z ρ
    simp
  | succ k ih =>
    rw [taped, thenBranch_branch]
    have sum1 := Fintype.sum_option (fun c : Option (↥S.messages) =>
      (match c with
        | none => next (P.send n b s history, none)
        | some reply => taped P n S b s k (history ++ [(P.send n b s history, reply.val)])
            (fun rest => next (P.send n b s history, some (reply, rest)))).branch z
        ((S.instrument history (P.send n b s history)).branch c ρ))
    rw [sum1]
    let R := S.receiver init
    let out (path : Option (↥S.messages × ReplyPath (↥S.messages) k)) :=
      let trace := replay P R n b s (k + 1) history path
      (next trace).branch z (R.runBranch (k + 1) history trace ρ)
    change _ = ∑ path, out path
    rw [Fintype.sum_option out, Fintype.sum_prod_type (fun p => out (some p))]
    dsimp only [out]
    simp only [replay, QuantumReceiver.runBranch]
    congr 1
    apply Finset.sum_congr rfl
    intro reply _
    exact ih _ _ _

private theorem taped_terminal (P : BitProtocol) (n : ℕ) (S : Step d) (b : Bool)
    (s : Bits (P.senderCoins n)) (ρ : Density d r)
    (next : PublicTrace (↥S.messages) (P.rounds n) → Instrument Ω d) (z : Ω) :
    (taped P n S b s (P.rounds n) [] next).branch z ρ.matrix =
      ∑ u : Label P n (S.receiver ρ), (next u.val).branch z (tapeBlock P (S.receiver ρ) n b s u) := by
  classical
  rw [taped_branch P n S b s ρ]
  let R := S.receiver ρ
  let F (u : Label P n R) := next u.val
  let V (u : Label P n R) := R.runBranch (P.rounds n) [] u.val ρ.matrix
  let lab (path : ReplyPath R.Reply (P.rounds n)) := replayLabel P R n b s path
  change (∑ path : ReplyPath R.Reply (P.rounds n), (F (lab path)).branch z (V (lab path))) =
    ∑ u : Label P n R, (F u).branch z (tapeBlock P R n b s u)
  have h (u : Label P n R) : (F u).branch z (tapeBlock P R n b s u) =
      ∑ path, if lab path = u then (F u).branch z (V u) else 0 := by
    change (F u).branch z (∑ path, if lab path = u then V u else 0) = _
    rw [branch_sum]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp_all
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro path _
  rw [Finset.sum_eq_single (lab path)]
  · simp
  · intro u _ h
    exact ite_eq_right (Ne.symm h)
  · simp

/-- If the tape was retained, reuse it. Otherwise draw a fresh independent uniform tape. -/
private def session (P : BitProtocol) (n : ℕ) (S : Step d) (b : Bool)
    (tape : Option (Bits (P.senderCoins n)))
    (next : PublicTrace (↥S.messages) (P.rounds n) → Instrument Ω d) : Instrument Ω d :=
  match tape with
  | some s => taped P n S b s (P.rounds n) [] next
  | none => mix (PMF.uniformOfFintype (Bits (P.senderCoins n))) fun s =>
      taped P n S b s (P.rounds n) [] next

private theorem session_branch (P : BitProtocol) (n : ℕ) (S : Step d) (b : Bool)
    (tape : Option (Bits (P.senderCoins n))) (ρ : Density d r)
    (next : PublicTrace (↥S.messages) (P.rounds n) → Instrument Ω d) (z : Ω) :
    (session P n S b tape next).branch z ρ.matrix =
      ∑ u : Label P n (S.receiver ρ), (next u.val).branch z
        (terminalBlock P n (S.receiver ρ) b tape u) := by
  cases tape with
  | some s => exact taped_terminal P n S b s ρ next z
  | none =>
    rw [session, mix_branch]
    let R := S.receiver ρ
    let F (u : Label P n R) := next u.val
    let p (s : Bits (P.senderCoins n)) := ((PMF.uniformOfFintype (Bits (P.senderCoins n))) s).toReal
    calc
      _ = ∑ s, ∑ u : Label P n R, p s • (F u).branch z (tapeBlock P R n b s u) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [taped_terminal P n S b s ρ]
        exact Finset.smul_sum
      _ = ∑ u : Label P n R, ∑ s, p s • (F u).branch z (tapeBlock P R n b s u) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        let A (s : Bits (P.senderCoins n)) : JointOperator d r := tapeBlock P R n b s u
        let c : ℝ := (Fintype.card (Bits (P.senderCoins n)) : ℝ)⁻¹
        change (∑ s, p s • (F u).branch z (A s)) = (F u).branch z (c • ∑ s, A s)
        have hp (s : Bits (P.senderCoins n)) : p s = c := by
          simp only [p, c, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hp]
        rw [branch_smul (F u) z c, branch_sum (F u), Finset.smul_sum]

variable {P : BitProtocol} {n m : ℕ} {History : Type}

private def tree (step : Fin m → History → Step d)
    (advance : (i : Fin m) → (history : History) →
      PublicTrace (↥(step i history).messages) (P.rounds n) → History)
    (retained : Fin m → Option (Bits (P.senderCoins n))) (bits : Fin m → Bool) :
    List (Fin m) → History → (History → Instrument Ω d) → Instrument Ω d
  | [], history, finish => finish history
  | i :: rest, history, finish =>
    session P n (step i history) (bits i) (retained i) fun trace =>
      let next := advance i history trace
      if MatrixSessionHybrid.PublicTrace.aborted trace then finish next
      else tree step advance retained bits rest next finish

/-- Compose the actual private instruments through the adaptive matrix session tree.
    Abort stops the sequence and sends the terminal program the recorded abort history. -/
def compile (D : Plan P n m d r History) (bits : Fin m → Bool) :
    List (Fin m) → History → (History → Instrument Ω d) → Instrument Ω d :=
  tree D.step D.advance D.retained bits

/-- Change the reference carried by the analysis plan while retaining its private operations. -/
def changeReference (D : Plan P n m d r History) (r' : ℕ) : Plan P n m d r' History where
  step := D.step
  advance := D.advance
  retained := D.retained
  test _ _ := 0
  test_range _ _ := ⟨le_rfl, zero_le_one⟩

/-- The compiled program uses only the plan's private session and history operations. -/
theorem compile_changeReference (D : Plan P n m d r History) (r' : ℕ) (bits : Fin m → Bool)
    (ls : List (Fin m)) (history : History) (finish : History → Instrument Ω d) :
    compile (changeReference D r') bits ls history finish = compile D bits ls history finish := rfl

private theorem tree_congr
    (step step' : Fin m → History → Step d)
    (advance : (i : Fin m) → (history : History) →
      PublicTrace (↥(step i history).messages) (P.rounds n) → History)
    (advance' : (i : Fin m) → (history : History) →
      PublicTrace (↥(step' i history).messages) (P.rounds n) → History)
    (retained retained' : Fin m → Option (Bits (P.senderCoins n)))
    (hs : step = step') (ha : HEq advance advance') (ht : retained = retained') :
    (tree step advance retained : (Fin m → Bool) → List (Fin m) → History →
      (History → Instrument Ω d) → Instrument Ω d) = tree step' advance' retained' := by
  subst step' retained'
  cases eq_of_heq ha
  rfl

/-- Two analysis plans with identical private operations compile to the same instrument. -/
theorem compile_congr {r' : ℕ} (D : Plan P n m d r History) (D' : Plan P n m d r' History)
    (hs : D.step = D'.step) (ha : HEq D.advance D'.advance) (ht : D.retained = D'.retained)
    (bits : Fin m → Bool) (ls : List (Fin m)) (history : History)
    (finish : History → Instrument Ω d) :
    compile D bits ls history finish = compile D' bits ls history finish :=
  congrFun (congrFun (congrFun (congrFun (tree_congr D.step D'.step D.advance D'.advance
    D.retained D'.retained hs ha ht) bits) ls) history) finish

@[simp] theorem compile_nil (D : Plan P n m d r History) (bits : Fin m → Bool)
    (history : History) (finish : History → Instrument Ω d) : compile D bits [] history finish = finish history := rfl

/-- One level of the compiled instrument has exactly the unnormalized joint state given by
    the adaptive transcript recursion. Each normalized conditional state carries its original
    branch weight. This identity also holds for entangled input registers. -/
theorem compile_branch_cons (D : Plan P n m d r History) (bits : Fin m → Bool)
    (i : Fin m) (rest : List (Fin m)) (history : History) (finish : History → Instrument Ω d)
    (z : Ω) (ρ : Density d r) :
    (compile D bits (i :: rest) history finish).branch z ρ.matrix =
      ∑ u : Label P n (D.receiver i history ρ),
        terminalMass P n (D.receiver i history ρ) (bits i) (D.retained i) u •
          (if MatrixSessionHybrid.PublicTrace.aborted u.val then
            (finish (D.advance i history u.val)).branch z (D.afterState i history ρ u).matrix
          else (compile D bits rest (D.advance i history u.val) finish).branch z
            (D.afterState i history ρ u).matrix) := by
  rw [compile, tree, session_branch]
  apply Finset.sum_congr rfl
  intro u _
  let R := D.receiver i history ρ
  let h' := D.advance i history u.val
  let stop := MatrixSessionHybrid.PublicTrace.aborted u.val
  let I := if stop then finish h' else compile D bits rest h' finish
  change I.branch z (terminalBlock P n R (bits i) (D.retained i) u) = _
  rw [terminalBlock_eq_mass_smul]
  let σ : JointOperator d r := (D.afterState i history ρ u).matrix
  let w := terminalMass P n R (bits i) (D.retained i) u
  change I.branch z (w • σ) = w •
    (if stop then (finish h').branch z σ else (compile D bits rest h' finish).branch z σ)
  rw [branch_smul I z w σ]
  dsimp only [I]
  by_cases h : stop = true <;> simp [h]

/-- A linear test of the compiled output gives the adaptive `Plan.run` score whenever the
    terminal instruments realize that test's terminal score. Born tests on the verifier and
    reference are linear tests of this form. -/
theorem score_compile_eq_run (D : Plan P n m d r History) (test : JointOperator d r →ₗ[ℝ] ℝ)
    (finish : History → Instrument Ω d) (z : Ω)
    (terminal : ∀ history (ρ : Density d r), test ((finish history).branch z ρ.matrix) = D.test history ρ)
    (bits : Fin m → Bool) (ls : List (Fin m)) (history : History) (ρ : Density d r) :
    test ((compile D bits ls history finish).branch z ρ.matrix) = D.run bits ls history ρ := by
  induction ls generalizing history ρ with
  | nil => exact terminal _ _
  | cons i rest ih =>
    rw [compile_branch_cons, Plan.run_cons, map_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [map_smul, smul_eq_mul]
    dsimp only [Plan.after]
    by_cases h : MatrixSessionHybrid.PublicTrace.aborted u.val = true
    · simp only [h, ite_true, terminal]
    · simp only [h, Bool.false_eq_true, ite_false, ih]

end
end OwfCommit.TranscriptInstrument
