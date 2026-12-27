import OwfCommit.Trees.TreeScheduleParameters
import OwfCommit.Trees.NativeRootHiding
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Public parameters of the commitment tree

The grid specifies thresholds at the source, internal nodes and root. For lengths
satisfying the source width inequality, these choices determine both phases of a tree
with the prescribed root width.
-/
namespace OwfCommit.ThresholdParameters
open NativeHonestTree NativeTreeProtocol
open scoped Classical
noncomputable section

def depth (n : ℕ) := Nat.clog 2 n
def k (n : ℕ) := max 1680 (depth n)
def output (n j : ℕ) := k n + 37 * (depth n-j)
def inputWidth (n d : ℕ) := max n d

abbrev Grid (n N : ℕ) := Fin n × (Fin (depth n) → Fin 7) × Fin (N+1)

theorem grid_count (n N : ℕ) : Fintype.card (Grid n N) = n * 7^(depth n) * (N+1) := by
  simp [Grid,mul_assoc]

theorem k_min (n : ℕ) : 1680 ≤ k n := Nat.le_max_left _ _
theorem output_pos (n j : ℕ) : 0 < output n j := by unfold output; have := k_min n; omega

theorem eventual_normal : ∀ᶠ n in Filter.atTop, output n 0 < n := by
  have growth (j : ℕ) : 1680 + 38*(12+j+1) ≤ 2^(12+j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 12+(j+1) = (12+j)+1 by omega, pow_succ]
      omega
  filter_upwards [Filter.eventually_ge_atTop (2^12+1)] with n hn
  have hn' : 1 < n := by omega
  have hl : 12 < depth n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 13 ≤ depth n by omega)
  have low := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn'
  change 2^(depth n).pred < n at low
  have pred : (depth n).pred = 12+j := by rw [hj,Nat.pred_eq_sub_one]; omega
  rw [pred] at low
  unfold output k
  have := growth j
  omega

def sourceWidth (n t : ℕ) (second : Bool) :=
  (if second then n-t else t) - (2*depth n+4)

def sourceSpec {n : ℕ} (d t : ℕ) (ht : t ≤ n) (normal : output n 0 < n) (second : Bool) : NodeSpec where
  inputWidth := inputWidth n d
  outputWidth := output n 0
  hashWidth := sourceWidth n t second
  outputFit := by have h := Nat.le_max_left n d; unfold inputWidth; omega
  hashFit := by
    unfold sourceWidth inputWidth
    have := Nat.le_max_left n d
    cases second <;> simp <;> omega

def branchWidth (j : Fin 7) (prev : ℕ) (second : Bool) :=
  (if second then 7-j.val else j.val+1) * (prev-1) - 3

def internal (n level : ℕ) (j : Fin 7) (second : Bool) : NodeSpec where
  inputWidth := 7*output n level
  outputWidth := output n (level+1)
  hashWidth := branchWidth j (output n level) second
  outputFit := by
    have h₁ := output_pos n level
    have h₂ : output n (level+1) ≤ output n level := by
      unfold output
      have h := Nat.sub_le_sub_left (Nat.le_succ level) (depth n)
      omega
    omega
  hashFit := by
    let m := if second then 7-j.val else j.val+1
    have hm : m ≤ 7 := by dsimp [m]; split <;> omega
    have h := Nat.mul_le_mul hm (Nat.sub_le (output n level) 1)
    change m * (output n level - 1) - 3 ≤ 2*(7*output n level)
    omega

/-- Integer division by 42 implements the floor with δ = 1/14. -/
def rootHash (N k β : ℕ) (second : Bool) :=
  ((42*(if second then N-β else β) + N)*k)/42

theorem rootHash_floor (N k β : ℕ) (second : Bool) :
    rootHash N k β second =
      ⌊(((if second then N-β else β : ℕ) : ℝ) + (1/14 : ℝ)*N/3)*k⌋₊ := by
  let a := if second then N-β else β
  change ((42*a + N)*k)/42 = ⌊((a : ℝ)+(1/14 : ℝ)*N/3)*k⌋₊
  rw [← Nat.floor_div_eq_div (K := ℝ) ((42*a + N)*k) 42]
  congr 1
  push_cast
  ring

/-- The index used in the root hiding proof is present in the public grid.
Both of its integer hash lengths coincide with the widths in that proof. -/
def rootIndex (N : ℕ) (p : ℝ) (hp : p ≤ 1) : Fin (N+1) :=
  ⟨NativeRootHiding.beta N p (1/14), Nat.lt_succ_of_le (NativeRootHiding.beta_le hp (by norm_num))⟩

theorem rootIndex_widths (N k : ℕ) (p : ℝ) (hp : p ≤ 1) :
    rootHash N k (rootIndex N p hp).val false = NativeRootHiding.firstWidth N k p (1/14) ∧
    rootHash N k (rootIndex N p hp).val true = NativeRootHiding.secondWidth N k p (1/14) :=
  ⟨rootHash_floor _ _ _ false, rootHash_floor _ _ _ true⟩

def lastLevel {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) :=
  (Overlap.sourceLevel f A.bucket).follow A.thresholds

theorem lastLevel_valid {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) :
    (lastLevel A).Valid := by
  apply Overlap.Level.Valid.follow
  refine ⟨fun _ => by dsimp [Overlap.sourceLevel]; positivity, ?_, ?_⟩
  · change (∑ _ : Bits n, 1/(2 : ℝ)^n) = 1
    have card : Fintype.card (Bits n) = 2^n := by simp [Bits]
    simp [card]
  · simpa [Overlap.Level.follow] using (A.overlap 0 (Nat.zero_le _)).1

/-- The two marginal bounds needed by the root estimates are consequences
of the amplified overlap and the pointwise cover at the last level. -/
theorem root_marginals {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) :
    let s := lastLevel A
    let p := Overlap.childMass s.weight s.first
    let r := Overlap.childMass s.weight s.second
    (1/14 : ℝ) ≤ p ∧ p ≤ 1 ∧ 1-p+1/14 ≤ r ∧ r ≤ 1 := by
  let s := lastLevel A
  have v := lastLevel_valid A
  change s.Valid at v
  have whole : 1/14 ≤ s.overlap := by
    have h := (A.overlap (depth n) le_rfl).2
    have allTake : A.thresholds.take (depth n) = A.thresholds := List.take_of_length_le A.length_eq.le
    rw [allTake] at h
    have hn : 0 < n := by have := A.positive; have := A.inRange; omega
    have hpow : (n : ℝ) ≤ 2^(depth n) := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    have hratio : 1 ≤ (2 : ℝ)^(depth n) / n := (one_le_div (by exact_mod_cast hn)).2 hpow
    rwa [min_eq_right (by linarith : (1/14 : ℝ) ≤ 2^(depth n)/n)] at h
  have upper (event : s.Carrier → Bool) : Overlap.childMass s.weight event ≤ 1 := by
    rw [← v.total]
    exact Finset.sum_le_sum fun x _ => by cases event x <;> simp [v.nonneg x]
  have inc : s.overlap ≤ Overlap.childMass s.weight s.first := by
    apply Finset.sum_le_sum
    intro x _
    cases h : s.first x <;> cases h' : s.second x <;> simp [h,h',v.nonneg x]
  have both : Overlap.childMass s.weight s.first + Overlap.childMass s.weight s.second =
      1 + s.overlap := by
    rw [← v.total]
    unfold Overlap.Level.overlap Overlap.childMass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have cover := v.cover x
    cases h : s.first x <;> cases h' : s.second x <;> simp_all
  exact ⟨whole.trans inc,upper _,by linarith,upper _⟩

def selected {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) (N : ℕ) : Grid n N :=
  (⟨A.bucket-1, by have := A.positive; have := A.inRange; omega⟩,
   fun j => A.thresholds.get (Fin.cast A.length_eq.symm j),
   rootIndex N _ (root_marginals A).2.1)

def rootSpec (n N : ℕ) (β : Fin (N+1)) (hN : 0 < N) (second : Bool) : NodeSpec where
  inputWidth := N*k n
  outputWidth := N
  hashWidth := rootHash N (k n) β.val second
  outputFit := by
    have h : 2*N ≤ N*k n := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left N (by have := k_min n; omega)
    omega
  hashFit := by
    have hb : (if second then N-β.val else β.val) ≤ N := by split <;> omega
    have h : (42*(if second then N-β.val else β.val) + N) * k n ≤ (84*N) * k n :=
      Nat.mul_le_mul_right _ (by omega)
    unfold rootHash
    rw [Nat.mul_assoc] at h
    omega

def widths {n : ℕ} (d : ℕ) {N : ℕ} (θ : Grid n N) (normal : output n 0 < n) : ℕ → NodeSpec × NodeSpec
  | 0 => let t := θ.1.val+1
         (sourceSpec d t θ.1.isLt normal false,sourceSpec d t θ.1.isLt normal true)
  | j+1 =>
    let threshold : Fin 7 := if hj : j < depth n then θ.2.1 ⟨j,hj⟩ else 0
    (internal n j threshold false,internal n j threshold true)

def tree {n N : ℕ} (d : ℕ) (θ : Grid n N) (normal : output n 0 < n) (hN : 0 < N) : Shape :=
  Shape.thresholdTree N (depth n) (rootSpec n N θ.2.2 hN false,rootSpec n N θ.2.2 hN true) (widths d θ normal)

theorem width_output {n N d} (θ : Grid n N) (normal : output n 0 < n) (j : ℕ) :
    ((widths d θ normal j).1.outputWidth,(widths d θ normal j).2.outputWidth) = (output n j,output n j) := by
  cases j <;> rfl

theorem final_output (n : ℕ) : output n (depth n) = k n := by simp [output]

def pad {m : ℕ} (u : ℕ) (x : Bits m) := List.ofFn x ++ List.replicate (u-m) false

theorem pad_width {m u : ℕ} (hm : m ≤ u) (x : Bits m) : (pad u x).length = u := by simp [pad]; omega

/-- Reject nonzero padding before evaluating f. At a normal length the
rejection word is shorter than every legal first source image. -/
def image {n d : ℕ} (f : Bits n → Bits d) (w : Message) : Message :=
  match InteractiveHashing.decodeBits n (w.take n) with
  | some x => if pad (inputWidth n d) x = w then pad (inputWidth n d) (f x) else []
  | none => []

theorem image_pad {n d : ℕ} (f : Bits n → Bits d) (x : Bits n) :
    image f (pad (inputWidth n d) x) = pad (inputWidth n d) (f x) := by
  have take : (pad (inputWidth n d) x).take n = List.ofFn x := by
    simpa only [pad,List.length_ofFn] using List.take_left (l₁ := List.ofFn x)
      (l₂ := List.replicate (inputWidth n d-n) false)
  simp [image,take,InteractiveHashing.decodeBits_ofFn]

theorem image_width {n d : ℕ} (f : Bits n → Bits d) (x : Bits n) :
    (image f (pad (inputWidth n d) x)).length = inputWidth n d := by
  rw [image_pad]
  exact pad_width (Nat.le_max_right n d) _

theorem grid_wellFormed {n N d : ℕ} (θ : Grid n N) (normal : output n 0 < n) (hN : 0 < N) :
    let F := tree d θ normal hN
    wellFormed [] (shapeTree false (inputWidth n d) F).firstOrder ∧
      wellFormed [] (shapeTree true (inputWidth n d) F).postorder := by
  apply thresholdTree_wellFormed
  · rfl
  · rfl
  · intro j _
    exact congrArg (fun z : ℕ × ℕ => 7*z.1) (width_output (d := d) θ normal j).symm
  · intro j _
    exact congrArg (fun z : ℕ × ℕ => 7*z.2) (width_output (d := d) θ normal j).symm
  · change N*k n = N * ((widths d θ normal (depth n)).1.outputWidth)
    rw [← final_output n]
    exact congrArg (fun z : ℕ × ℕ => N*z.1) (width_output (d := d) θ normal (depth n)).symm
  · change N*k n = N * ((widths d θ normal (depth n)).2.outputWidth)
    rw [← final_output n]
    exact congrArg (fun z : ℕ × ℕ => N*z.2) (width_output (d := d) θ normal (depth n)).symm

/-- Each public parameter choice determines an executable two-phase tree. Its root returns
`N` bits, represented by `inputPred + 1` in the copy format. The honest parties read
their outputs from the execution logs. -/
def code {n d pred : ℕ} (f : Bits n → Bits d) (θ : Grid n (pred+1)) (normal : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) :
    let F := tree d θ normal (Nat.zero_lt_succ _)
    TwoPhaseCommitment.TreeCode (primitives (image f) target mask) pred
      (clock (NativeTape.Reader.firstSources F ++ NativeTape.Reader.firstParents F))
      (clock (NativeTape.Reader.secondOrder F))
      (NativeTape.Reader.sender (pad (m := n) (inputWidth n d)) F (pred+1)).width
      (NativeTape.Reader.receiver F).width :=
  checkedCode (pad (inputWidth n d)) _ (image f) target mask
    (image_width f) (fun x => pad_width (Nat.le_max_left n d) x)
    (grid_wellFormed θ normal (Nat.zero_lt_succ _)).1 (grid_wellFormed θ normal (Nat.zero_lt_succ _)).2
    ⟨rfl,rfl⟩

end
end OwfCommit.ThresholdParameters
