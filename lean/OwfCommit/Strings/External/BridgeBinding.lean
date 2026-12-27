import OwfCommit.Strings.External.BridgeOpening
import OwfCommit.Strings.Security

/-!
# Binding for nonuniform choices from a fixed finite set of length functions

For each candidate length, run one uniform sender with the total opening
procedure. At every parameter where this candidate is correct, the entire
experiment agrees with the original one. This gives a finite collection
of negligible bounds, without asking a reduction to compute which
candidate is correct. The number of candidates is fixed independently of n.
-/
namespace OwfCommit.LengthBridge

open Filter
open scoped ENNReal
open StringCommitment
open StringOpening (Test)
open SharedOpening (blankState)
open ProverInitializationScript (Script)
open NPStreamGraphScore (scoreMean)
open FixedExecution (execution)
open ArgumentImplementationJobs (unary_room)
open WordAlgorithmJoin (number plus)
open WordAlgorithmSub (minus)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400

variable {m g : ℕ → ℕ} {A : Sender m} (P : BitProtocol)

/-- At a parameter with matching lengths the public transcript, private
classical control and conditional quantum memory have the same joint law.
This assertion does not need any hypothesis on the opening procedure. -/
theorem resize_committed (response : Response A) {n : ℕ} (same : m n = g n) :
    committed P A n = committed P (resize A response g) n := by
  let B := resize A response g
  have size : space P A n = space P B n := by simp [space, B, resize, same]
  have send (t c) (ρ : Memory A n) :
      (issue P A n t c).run 1 ρ = (issue P B n t c).run 1 ρ := by
    change (Script.call (space P A n) (A.send n t c).word (A.report n t c)).run 1 ρ =
      (Script.call (space P B n) (A.send n t c).word (A.report n t c)).run 1 ρ
    rw [size]
  have rounds_eq (j : ℕ) (x : Result A n) (r : Tape P n) :
      current P A n j x r = current P B n j x r := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [current_next, current_next, ih]
      apply congrArg (PMF.bind _)
      funext y
      rw [send]
      rfl
  have batch_eq (l : ℕ) (z : Result A n) : batch P A n l z = batch P B n l z := by
    induction l with
    | zero => rw [batch, batch, Nat.zero_mul]; rfl
    | succ l ih =>
      rw [batch_succ, batch_succ, ih]
      apply congrArg (PMF.bind _)
      funext y
      rw [session_run, session_run]
      apply congrArg (PMF.bind _)
      funext r
      rw [rounds_eq]
      rfl
  change batch P A n (m n) (initial, blankState 0) = batch P B n (g n) (initial, blankState 0)
  rw [same, batch_eq]

private theorem test_congr {l k : ℕ} (T : Test l) (U : Test k) (same : l = k)
    (dim : T.dim = U.dim)
    (trace : ∀ i, HEq (T.transcript i) (U.transcript (Fin.cast same i)))
    (bit : ∀ i, HEq (T.bit i) (U.bit (Fin.cast same i)))
    (witness : ∀ i, HEq (T.witness i) (U.witness (Fin.cast same i)))
    (state : HEq T.state U.state) (effect : HEq T.effect U.effect) (n : ℕ) :
    T.signedGap P n = U.signedGap P n := by
  subst k
  rcases T with ⟨d, t, b, w, s, e, _⟩
  rcases U with ⟨d', t', b', w', s', e', _⟩
  change d = d' at dim
  subst d'
  have ht : t = t' := funext fun i => eq_of_heq (trace i)
  have hb : b = b' := funext fun i => eq_of_heq (bit i)
  have hw : w = w' := funext fun i => eq_of_heq (witness i)
  have hs : s = s' := eq_of_heq state
  have he : e = e' := eq_of_heq effect
  subst t' b' w' s' e'
  rfl

/-- The same openings at every basis coordinate preserve verification,
the measurement of the message alone and the signed unconditional gap. -/
theorem resize_gap {response : Response A} (correct : Agrees A response)
    {n : ℕ} (same : m n = g n) :
    gap P A n = gap P (resize A response g) n := by
  rw [gap, gap, resize_committed P response same]
  apply congrArg (scoreMean _)
  funext z
  refine test_congr P _ _ same rfl (fun _ => HEq.rfl) ?_ ?_ HEq.rfl HEq.rfl n
  · intro j
    exact heq_of_eq (funext fun i => congrArg Prod.fst (correct n z.1.1 z.1.2 i j).symm)
  · intro j
    exact heq_of_eq (funext fun i => congrArg Prod.snd (correct n z.1.1 z.1.2 i j).symm)

variable {P} {ι : Type} [Finite ι]

/-- No uniformity assumption is imposed on the choice of a candidate.
Only eventual coverage matters for a negligible advantage. -/
theorem binding_of_cover (lengths : ι → ℕ → ℕ)
    (cover : ∀ᶠ n in atTop, ∃ i, m n = lengths i n)
    (secure : ∀ i, Binding P (lengths i)) : Binding P m := by
  intro A a
  obtain ⟨response, correct, uniform⟩ := extend_sender a
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  have all : ∀ᶠ n in atTop, ∀ i,
      ENNReal.ofReal |gap P (resize A response (lengths i)) n| < (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k :=
    eventually_all.mpr fun i => negligible_iff_eventually_lt_inv_pow.mp
      (secure i _ (uniform (lengths i))) k
  filter_upwards [cover, all] with n h small
  obtain ⟨i, same⟩ := h
  rw [resize_gap P correct same]
  exact small i

theorem binding_of_generated_cover (ok : Public P) (single : CollapseBinding execution P)
    (lengths : ι → ℕ → ℕ) (computed : ∀ i, Generated (lengths i))
    (cover : ∀ᶠ n in atTop, ∃ i, m n = lengths i n) : Binding P m :=
  binding_of_cover lengths cover fun i => binding ok (computed i) single

/-- Bounded, arbitrarily chosen additive fluctuations around one
generated schedule are allowed, also when the lower endpoint truncates
to zero. The actual schedule need not be generated. -/
theorem binding_nearby (ok : Public P) (single : CollapseBinding execution P)
    (base : Generated g) (C : ℕ)
    (close : ∀ᶠ n in atTop, g n ≤ m n + C ∧ m n ≤ g n + C) : Binding P m := by
  let lengths := fun i : Fin (2*C+1) => fun n => g n - C + i.val
  apply binding_of_generated_cover ok single lengths
  · intro i
    have F := unary_room id
    exact plus F (minus F base (number F C)) (number F i.val)
  filter_upwards [close] with n h
  refine ⟨⟨m n - (g n - C), by omega⟩, ?_⟩
  dsimp only [lengths]
  omega

/-- Every bounded sequence of public lengths has collapse-binding in
the original sender model, including sequences with no generator. -/
theorem binding_bounded (ok : Public P) (single : CollapseBinding execution P)
    (C : ℕ) (bound : ∀ᶠ n in atTop, m n ≤ C) : Binding P m := by
  apply binding_nearby ok single (g := fun _ => 0) (number (unary_room id) 0) C
  simpa using bound

end
end OwfCommit.LengthBridge
