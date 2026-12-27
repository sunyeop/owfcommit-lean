import OwfCommit.Hashing.TargetReduction.Mean

/-! A finite reduction with one classical query and an arbitrary response kernel. Key editing precedes the query. Parsing uses only the edited key and the returned word. -/
namespace OwfCommit.TargetReductionBound

open TargetReductionMean
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {K J X Y Z C I : Type} {v : ℕ}

structure Trial (v : ℕ) (K X Y I : Type) where
  eval : K → X → Y
  edit : I → Bits v → K → X → K
  read : I → K → X → Bits v

structure Law (K C : Type) [Fintype C] where
  w : K → C → ℝ
  pos : ∀ k c, 0 ≤ w k c
  mass : ∀ k, ∑ c, w k c ≤ 1

variable [Fintype C]

namespace Law

def pull (p : Law K C) (f : J → K) : Law J C := ⟨fun j => p.w (f j),
  fun _ => p.pos _,fun _ => p.mass _⟩

def chance (p : Law K C) (k : K) (A : C → Prop) := ∑ c, mark (A c) * p.w k c

theorem positive (p : Law K C) (k : K) (A : C → Prop) : 0 ≤ p.chance k A :=
  Finset.sum_nonneg fun c _ => mul_nonneg (mark_pos _) (p.pos k c)

theorem le (p : Law K C) (k : K) (A : C → Prop) : p.chance k A ≤ 1 := by
  apply le_trans _ (p.mass k)
  exact Finset.sum_le_sum fun c _ => mul_le_of_le_one_left (p.pos k c) (mark_le _)

theorem mono (p : Law K C) (k : K) {A B : C → Prop} (h : ∀ c, A c → B c) :
    p.chance k A ≤ p.chance k B :=
  Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (mark_mono (h c)) (p.pos k c)

theorem union [Fintype I] (p : Law K C) (k : K) {A : C → Prop} {B : I → C → Prop}
    (h : ∀ c, A c → ∃ i, B i c) :
    p.chance k A ≤ ∑ i, p.chance k (B i) := by
  unfold chance
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  apply Finset.sum_le_sum
  intro c _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mark_union (h c)) (p.pos k c)

theorem split [Fintype I] (p : Law K C) (k : K) (E : Prop) {A : C → Prop} {B : I → C → Prop}
    (h : ¬ E → ∀ c, A c → ∃ i, B i c) :
    p.chance k A ≤ mark E + ∑ i, p.chance k (B i) := by
  by_cases e : E
  · rw [mark_yes e]
    exact le_add_of_le_of_nonneg (p.le _ _) (Finset.sum_nonneg fun _ _ => p.positive _ _)
  · exact le_add_of_nonneg_of_le (mark_pos _) (p.union _ (h e))

end Law

variable [Fintype K] [Fintype I]

namespace Trial

variable (t : Trial v K X Y I) (g : Bits v → Bits v)
    (p : Law K C) (z : K → C → X) (x : X)

def collides (k : K) (x y : X) := x ≠ y ∧ t.eval k y = t.eval k x

def win := avg fun k => p.chance k fun c => t.collides k x (z k c)

def report (i : I) (y : Bits v) (k : K) :=
  let k' := t.edit i y k x
  p.chance k' fun c => g (t.read i k' (z k' c)) = y

def score := ∑ i, avg fun u => avg fun k => t.report g p z x i (g u) k

omit [Fintype K] [Fintype I] in
theorem report_nn (i : I) (y : Bits v) (k : K) : 0 ≤ t.report g p z x i y k :=
  p.positive _ _

def Bound (e : ℝ) : Prop :=
  ∀ {C : Type} [Fintype C] (p : Law K C) (z : K → C → X) (x : X),
    t.win p z x ≤ e + t.score g p z x

theorem lift [Fintype J] [Nonempty J] {e : ℝ} (secure : t.Bound g e)
    (p : Law J C) (z : J → C → X) (a : J → X)
    (embed : J → K → J)
    (resample : ∀ f : J → ℝ, avg f = avg (fun j => avg (fun k => f (embed j k))))
    (stable : ∀ j k, a (embed j k) = a j)
    (same : ∀ j k l, embed (embed j k) l = embed j l)
    (take : J → K) (reads : ∀ j k, take (embed j k) = k) :
    avg (fun j => p.chance j fun c => t.collides (take j) (a j) (z j c)) ≤
      e + ∑ i, avg (fun u => avg fun j =>
        let j' := embed j (t.edit i (g u) (take j) (a j))
        p.chance j' fun c => g (t.read i (take j') (z j' c)) = g u) := by
  rw [resample]
  have h := avg_mono fun j => secure (p.pull (embed j)) (fun k => z (embed j k)) (a j)
  apply le_trans _ (h.trans_eq _)
  · apply le_of_eq
    simp only [win,Law.chance,Law.pull,stable,reads]
  · rw [avg_add,avg_const]
    congr 1
    unfold score
    rw [avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [avg_comm]
    apply avg_congr
    intro u
    conv_rhs => rw [resample]
    simp only [report,Law.chance,Law.pull,stable,reads,same]

end Trial

end
end OwfCommit.TargetReductionBound
