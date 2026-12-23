import V19RootReplay
import NativeSubtreeHiding

/-! A root child contains an independent tuple of n-bit source inputs
and independent private coins. Its membership law is the actual marginal
of the final amplified level, including the coins omitted by that event. -/
namespace OwfCommit.V19ChildLaw
open NativeRootHiding V19Parameters
open scoped BigOperators Classical
noncomputable section

def Flat (s : Overlap.Level) : Prop :=
  ∀ x, s.weight x = (Fintype.card s.Carrier : ℝ)⁻¹

private theorem flat_parent (s : Overlap.Level) (uniform : Flat s) (j : Fin 7) :
    Flat (s.parent j) := by
  intro x
  change (∏ i, s.weight (x i)) = (Fintype.card (Fin 7 → s.Carrier) : ℝ)⁻¹
  simp_rw [show ∀ i, s.weight (x i) = (Fintype.card s.Carrier : ℝ)⁻¹ from fun i => uniform (x i)]
  simp

private theorem flat_follow (s : Overlap.Level) (uniform : Flat s) (js : List (Fin 7)) :
    Flat (s.follow js) := by
  induction js generalizing s with
  | nil => exact uniform
  | cons j js ih => exact ih (s.parent j) (flat_parent s uniform j)

variable {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))

theorem flat : Flat (lastLevel A) := by
  apply flat_follow
  intro x
  change 1/(2:ℝ)^n = (Fintype.card (Bits n) : ℝ)⁻¹
  simp [Bits]

instance occupied : Nonempty (lastLevel A).Carrier := by
  classical
  by_contra h
  have : IsEmpty (lastLevel A).Carrier := not_nonempty_iff.mp h
  have ht := (lastLevel_valid A).total
  simp at ht

abbrev Tape (aux : ℕ) := (lastLevel A).Carrier × Bits aux

def mark (second : Bool) : (lastLevel A).Carrier → Bool :=
  if second then (lastLevel A).second else (lastLevel A).first

def event (aux : ℕ) (second : Bool) (x : Tape A aux) := mark A second x.1

def coin (aux : ℕ) (second : Bool) : Set.Icc (0 : ℝ) 1 :=
  ChildTapes.iidCoin (PMF.uniformOfFintype (Tape A aux)) (event A aux second)

theorem coin_eq (aux : ℕ) (second : Bool) :
    (coin A aux second : ℝ) = Overlap.childMass (lastLevel A).weight (mark A second) := by
  classical
  change (∑ x : Tape A aux, if event A aux second x then
    ((PMF.uniformOfFintype (Tape A aux)) x).toReal else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : mark A second x = true
  · simp [event,h,PMF.uniformOfFintype_apply,Tape,Fintype.card_prod,flat A x]
  · simp [event,h]

def tapes (aux : ℕ) (second : Bool) (N : ℕ) : ChildTapes N (Tape A aux) (coin A aux second) :=
  ChildTapes.iid N (PMF.uniformOfFintype (Tape A aux)) (event A aux second)

def marginal (second : Bool) := if second then V19RootReplay.secondCoin A else V19RootReplay.firstCoin A

theorem coin_marginal (aux : ℕ) (second : Bool) : coin A aux second = marginal A second := by
  apply Subtype.ext
  rw [coin_eq]
  cases second <;> rfl

def rootTapes (aux : ℕ) (second : Bool) (N : ℕ) : ChildTapes N (Tape A aux) (marginal A second) :=
  coin_marginal A aux second ▸ tapes A aux second N

section Survival
variable {X : Type} [Fintype X] {N : ℕ} {p : Set.Icc (0 : ℝ) 1}
    (T : ChildTapes N X p)

theorem initialPattern (b : Fin N → Bool) :
    (∑ x : Fin N → X, if (fun i => T.membership i (x i)) = b then ∏ i, T.law i (x i) else 0) =
      patternWeight p b := by
  classical
  rw [patternWeight_product]
  rw [show (∏ i, coinWeight p (b i)) =
      ∏ i, ∑ x, if T.membership i x = b i then T.law i x else 0 from
        Finset.prod_congr rfl (fun i _ => (T.coin_law i (b i)).symm)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => T.membership i (x i)) = b
  · simp [congrFun h]
  · have differs : ∃ i, T.membership i (x i) ≠ b i := by
      by_contra! same
      exact h (funext same)
    obtain ⟨i,hi⟩ := differs
    rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

/-- Read the initial independent child tapes from a single honest tape.
The membership-pattern mean is the input needed by the measured prefix
bound, before selecting any successful first opening. -/
theorem read_pattern {Ω : Type} [Fintype Ω] (read : Ω → Fin N → X)
    (joint : ∀ x, (∑ s, if read s = x then (Fintype.card Ω : ℝ)⁻¹ else 0) =
      ∏ i, T.law i (x i)) (b : Fin N → Bool) :
    SharedHiding.mean (fun s => if (fun i => T.membership i (read s i)) = b then 1 else 0) =
      patternWeight p b := by
  classical
  rw [← initialPattern T b]
  simp_rw [← joint,Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  unfold SharedHiding.mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (read s)]
  · split_ifs <;> simp_all
  · intro x _ ne
    simp [Ne.symm ne]
  · simp

end Survival

open NativeSubtreeHiding

/-- Serialize the visits to the children using the actual receiver's
transition table. The child event probability and the public path decoder
are determined by this construction. -/
def localRun {M : Type} [Fintype M] [Nonempty M] {N aux : ℕ} (second : Bool)
    {messages : Finset Message} (Q : ClassicalInteraction.ReplyPolicy messages) (wire : M ↪ Message)
    (child : Fin N → LocalWire (Tape A aux) (Bits (k n)) M) (todo : List (Fin N))
    (histories : Fin N → Transcript) (start : Transcript)
    (selected : ∀ i g, (LocalWire.profile child wire todo histories i).Attains
      ((rootTapes A aux second N).conditional i true) g → g ≤ NativeNodeHiding.weakRate (k n)) :
    V19RootReplay.LocalRun N (k n) (marginal A second) :=
  let policy := ReplyTable.ofPolicy Q wire
  let visits := LocalWire.assemble child wire todo histories
  let compiled := visits.compile policy start
  { X := Tape A aux
    M := M
    tapes := rootTapes A aux second N
    child := LocalWire.profile child wire todo histories
    run := compiled.run
    legal := visits.compile_valid policy start
    trace := compiled.view
    selected := selected }

end
end OwfCommit.V19ChildLaw
