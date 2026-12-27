import OwfCommit.Extraction.NativeIHSource
import OwfCommit.Binding.NativeSenderOpening
import OwfCommit.Binding.NativeTape

/-! Causal transfer of fixed-set interactive hashing bounds. -/
namespace OwfCommit.CausalIH

open ClassicalInteraction InteractiveHashing NativeIHSource
open scoped Classical ENNReal
noncomputable section

def expect {X : Type} (μ : PMF X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, μ x * f x

theorem expect_mono {X : Type} (μ : PMF X) {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    expect μ f ≤ expect μ g :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) zero_le

@[simp] theorem expect_pure {X : Type} (x : X) (f : X → ℝ≥0∞) :
    expect (PMF.pure x) f = f x := by
  unfold expect
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [PMF.pure_apply, hy]

@[simp] theorem expect_const {X : Type} (μ : PMF X) (c : ℝ≥0∞) :
    expect μ (fun _ => c) = c := by
  rw [expect, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

theorem expect_le_const {X : Type} (μ : PMF X) (f : X → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ x, f x ≤ c) : expect μ f ≤ c :=
  (expect_mono μ h).trans_eq (expect_const μ c)

theorem expect_bind {X Y : Type} (μ : PMF X) (ν : X → PMF Y) (f : Y → ℝ≥0∞) :
    expect (μ.bind ν) f = expect μ (fun x => expect (ν x) f) := by
  unfold expect
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

theorem expect_map {X Y : Type} (μ : PMF X) (g : X → Y) (f : Y → ℝ≥0∞) :
    expect (μ.map g) f = expect μ (fun x => f (g x)) := by
  rw [PMF.map, expect_bind]
  simp only [Function.comp_apply, expect_pure]

theorem expect_indicator {X : Type} (μ : PMF X) (test : X → Bool) :
    expect μ (fun x => if test x then 1 else 0) = (μ.map test) true := by
  rw [expect, PMF.map_apply]
  apply tsum_congr
  intro x
  cases test x <;> simp

/-- A total deterministic sender at a fixed prefix. Its only new input at
each node is the current triangular row, and that node chooses a continuation. -/
def Strategy : ℕ → ℕ → Type
  | 0, _ => Unit
  | m+1, k => Bits (k+m) → Bool × Strategy m k

def Strategy.transcript : {m k : ℕ} → Strategy m k → Rows m k → PublicTranscript m k
  | 0, _, _, _ => ()
  | _+1, _, a, (row,tail) => ((row,(a row).1),transcript (a row).2 tail)

def Strategy.law {m k : ℕ} (a : Strategy m k) : PMF (PublicTranscript m k) :=
  (uniformRows k m).map (transcript a)

private def tailReward {m k : ℕ} (reward : PublicTranscript (m+1) k → ℝ≥0∞)
    (row : Bits (k+m)) (b : Bool) (t : PublicTranscript m k) : ℝ≥0∞ :=
  reward ((row,b),t)

/-- Optimize after the current row is sampled and before the remaining rows. -/
def best : {m k : ℕ} → (PublicTranscript m k → ℝ≥0∞) → ℝ≥0∞
  | 0, _, reward => reward ()
  | m+1, k, reward => expect (PMF.uniformOfFintype (Bits (k+m))) fun row =>
      max (best (tailReward reward row false)) (best (tailReward reward row true))

private def choose {m k : ℕ} (reward : PublicTranscript (m+1) k → ℝ≥0∞)
    (row : Bits (k+m)) : Bool :=
  decide (best (tailReward reward row false) ≤ best (tailReward reward row true))

private theorem chosen_best {m k : ℕ} (reward : PublicTranscript (m+1) k → ℝ≥0∞)
    (row : Bits (k+m)) :
    best (tailReward reward row (choose reward row)) =
      max (best (tailReward reward row false)) (best (tailReward reward row true)) := by
  by_cases h : best (tailReward reward row false) ≤ best (tailReward reward row true)
  · simp [choose, h]
  · simp [choose, h, max_eq_left (le_of_not_ge h)]

def optimal : {m k : ℕ} → (PublicTranscript m k → ℝ≥0∞) → Strategy m k
  | 0, _, _ => ()
  | _+1, _, reward => fun row =>
      let b := choose reward row
      (b,optimal (tailReward reward row b))

theorem optimal_attains {m k : ℕ} (reward : PublicTranscript m k → ℝ≥0∞) :
    expect (optimal reward).law reward = best reward := by
  induction m with
  | zero =>
    change expect ((PMF.pure (α := Rows 0 k) ()).map ((optimal reward).transcript)) reward = reward ()
    erw [expect_map (PMF.pure (α := Rows 0 k) ()) (optimal reward).transcript, expect_pure]
    rfl
  | succ m ih =>
    rw [Strategy.law, uniformRows, best, expect_map, expect_bind]
    congr 1
    funext row
    erw [expect_map (uniformRows k m) (fun tail => ((row,tail) : Rows (m+1) k))]
    change expect (uniformRows k m) (fun tail =>
      tailReward reward row (choose reward row)
        (Strategy.transcript (optimal (tailReward reward row (choose reward row))) tail)) = _
    rw [← expect_map (uniformRows k m)]
    change expect (optimal (tailReward reward row (choose reward row))).law
      (tailReward reward row (choose reward row)) = _
    rw [ih, chosen_best]

/-- Stopping gets zero reward. The terminal evaluation uses the public
completed transcript, with the private successor state retained by the run. -/
def score {X : Type} {m k : ℕ} (reward : PublicTranscript m k → ℝ≥0∞) :
    Option (PublicTranscript m k × X) → ℝ≥0∞
  | none => 0
  | some (τ,_) => reward τ

/-- A randomized or measured sender using the actual fresh-row recursion is
dominated by the same value for every private state at the prefix. -/
theorem run_le_best {X : Type} (S : Sender X) (m k position : ℕ) (s : X)
    (reward : PublicTranscript m k → ℝ≥0∞) :
    expect (S.run m k position s) (score reward) ≤ best reward := by
  induction m generalizing position s with
  | zero => simp [Sender.run, score, best]
  | succ m ih =>
    rw [Sender.run, expect_bind, best]
    refine expect_mono _ fun row => ?_
    rw [expect_bind]
    apply expect_le_const
    intro answer
    rcases answer with _ | ⟨b,s'⟩
    · rw [expect_pure]
      exact zero_le
    · rw [expect_map]
      have h := ih (position+1) s' (tailReward reward row b)
      have lift_score : (fun x : Option (PublicTranscript m k × X) =>
          score reward (x.map fun p => (((row,b),p.1),p.2))) =
          score (tailReward reward row b) := by
        funext x
        cases x <;> rfl
      rw [lift_score]
      exact h.trans (by cases b <;> first | exact le_max_left _ _ | exact le_max_right _ _)

theorem run_le_deterministic {X : Type} (S : Sender X) (m k position : ℕ) (s : X)
    (reward : PublicTranscript m k → ℝ≥0∞) :
    expect (S.run m k position s) (score reward) ≤ expect (optimal reward).law reward := by
  rw [optimal_attains]
  exact run_le_best S m k position s reward

/-- Bind a reached prefix, including its abort branch, to a new independent
triangular suffix. The prefix can contain the fixed set and the exact posterior. -/
def afterPrefix {H X : Type} (S : Sender X) (m k position : ℕ) (μ : PMF (Option (H × X))) :
    PMF (Option (H × (PublicTranscript m k × X))) :=
  μ.bind fun
    | none => PMF.pure none
    | some (h,s) => (S.run m k position s).map (Option.map (h, ·))

def prefixScore {H X : Type} {m k : ℕ} (reward : H → PublicTranscript m k → ℝ≥0∞) :
    Option (H × (PublicTranscript m k × X)) → ℝ≥0∞
  | none => 0
  | some (h,τ,_) => reward h τ

theorem afterPrefix_le {H X : Type} (S : Sender X) (m k position : ℕ)
    (μ : PMF (Option (H × X))) (reward : H → PublicTranscript m k → ℝ≥0∞)
    (B : H → ℝ≥0∞) (classical : ∀ h (a : Strategy m k), expect a.law (reward h) ≤ B h) :
    expect (afterPrefix S m k position μ) (prefixScore reward) ≤
      expect μ (fun p => p.elim 0 fun x => B x.1) := by
  rw [afterPrefix, expect_bind]
  refine expect_mono _ fun p => ?_
  rcases p with _ | ⟨h,s⟩
  · simp [prefixScore]
  · rw [expect_map]
    have lift_score : (fun x : Option (PublicTranscript m k × X) =>
        prefixScore reward (x.map (h, ·))) = score (reward h) := by
      funext x
      cases x <;> rfl
    rw [lift_score]
    exact (run_le_deterministic S m k position s (reward h)).trans (classical h _)

/-- Compatible private indices for a fixed set of full labels. `lookup` is
injective, so this is also the number of compatible full labels in the set. -/
def compatibleCount {m k : ℕ} (Γ : Finset (Bits (k+m))) (τ : PublicTranscript m k) : ℕ :=
  (Finset.univ.filter fun z : Bits k => lookup τ z ∈ Γ).card

theorem compatibleCount_eq_card_image {m k : ℕ} (Γ : Finset (Bits (k+m)))
    (τ : PublicTranscript m k) :
    compatibleCount Γ τ = ((Finset.univ.image (lookup τ)) ∩ Γ).card := by
  have image : (Finset.univ.filter fun z : Bits k => lookup τ z ∈ Γ).image (lookup τ) =
      (Finset.univ.image (lookup τ)) ∩ Γ := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨⟨z,rfl⟩,h⟩
    · rintro ⟨⟨z,rfl⟩,h⟩
      exact ⟨z,h,rfl⟩
  rw [← image, Finset.card_image_of_injective _ (lookup_injective τ)]
  rfl

def meanReward {m k : ℕ} (Γ : Finset (Bits (k+m))) (τ : PublicTranscript m k) : ℝ≥0∞ :=
  compatibleCount Γ τ

def twoReward {m k : ℕ} (Γ : Finset (Bits (k+m))) (τ : PublicTranscript m k) : ℝ≥0∞ :=
  if 2 ≤ compatibleCount Γ τ then 1 else 0

def labelDensity {q : ℕ} (Γ : Finset (Bits q)) : ℝ := (Γ.card : ℝ) / (2 : ℝ)^q

def hnorvMean {m k : ℕ} (Γ : Finset (Bits (k+m))) : ℝ≥0∞ :=
  ENNReal.ofReal (24 + (2 : ℝ)^(k+1) * labelDensity Γ)

def hnorvTwoRate {m k : ℕ} (c : ℝ) (Γ : Finset (Bits (k+m))) : ℝ≥0∞ :=
  ENNReal.ofReal (c * ((k+m : ℕ) : ℝ)^4 * Real.sqrt ((2 : ℝ)^k * labelDensity Γ))

def hnorvTwo {m k : ℕ} (c : ℝ) (Γ : Finset (Bits (k+m))) : ℝ≥0∞ :=
  min 1 (hnorvTwoRate c Γ)

/-- The fixed-set mean and two-output bounds for this triangular receiver.
`TriangularTwo.fixedSet` proves them for all input and output widths. -/
structure ClassicalFixedSet (m k : ℕ) (c : ℝ) : Prop where
  mean : ∀ (Γ : Finset (Bits (k+m))) (a : Strategy m k), expect a.law (meanReward Γ) ≤ hnorvMean Γ
  two : ∀ (Γ : Finset (Bits (k+m))) (a : Strategy m k), expect a.law (twoReward Γ) ≤ hnorvTwoRate c Γ

theorem ClassicalFixedSet.two_capped {m k : ℕ} {c : ℝ} (classicalIH : ClassicalFixedSet m k c)
    (Γ : Finset (Bits (k+m))) (a : Strategy m k) : expect a.law (twoReward Γ) ≤ hnorvTwo c Γ := by
  refine le_min (expect_le_const _ _ _ ?_) (classicalIH.two Γ a)
  intro τ
  unfold twoReward
  split <;> simp

/-- Transfer the two fixed-set HNORV inequalities from deterministic strategies.
The set is selected from the reached prefix before any of the fresh rows. -/
theorem fixedSet_bounds {H X : Type} (S : Sender X) (m k position : ℕ)
    (μ : PMF (Option (H × X))) (Γ : H → Finset (Bits (k+m)))
    (meanBound twoBound : H → ℝ≥0∞)
    (classicalMean : ∀ h (a : Strategy m k), expect a.law (meanReward (Γ h)) ≤ meanBound h)
    (classicalTwo : ∀ h (a : Strategy m k), expect a.law (twoReward (Γ h)) ≤ twoBound h) :
    expect (afterPrefix S m k position μ) (prefixScore fun h => meanReward (Γ h)) ≤
        expect μ (fun p => p.elim 0 fun x => meanBound x.1) ∧
      expect (afterPrefix S m k position μ) (prefixScore fun h => twoReward (Γ h)) ≤
        expect μ (fun p => p.elim 0 fun x => twoBound x.1) :=
  ⟨afterPrefix_le S m k position μ _ _ classicalMean,
    afterPrefix_le S m k position μ _ _ classicalTwo⟩

section Native

open NativeSenderOpening ProverInstruments

abbrev WireState (C : Circuit) := Transcript × C.Control × State C.memory

variable (C : Circuit) (live : Transcript → Bool)

/-- A real measured send followed by its classical receiver reply. The
shape of the sender word and the complete public exchange are checked. -/
def wireExchange (j : ℕ) (s : WireState C) (reply : Message) (validWord : Message → Bool) :
    PMF (Option (Message × WireState C)) :=
  ((C.send j s.1 s.2.1).run s.2.2).map fun
    | none => none
    | some (word,c,ρ) =>
      let t := s.1 ++ [(word,reply)]
      if validWord word && live t then some (word,t,c,ρ) else none

/-- At a scheduled exchange, compare the local replay with the project's
guarded sender-first process on the same receiver tape and measured state. -/
theorem wireExchange_eq_step (P : BitProtocol) (n j : ℕ) (p : Position C P n)
    (reply : Message) (validWord : Message → Bool)
    (receiver : ∀ word, validWord word = true → P.reply n p.tape p.transcript word = reply)
    (grammar : ∀ word, live (exchange C P n p word) = true → validWord word = true) :
    (wireExchange C live j (p.transcript,p.control,p.state) reply validWord).map (Option.map Prod.snd) =
      ((process C P n live).step j p).map (Option.map fun q => (q.transcript,q.control,q.state)) := by
  simp only [wireExchange, process, PMF.map_comp, Function.comp_def]
  congr 1
  funext out
  rcases out with _ | ⟨word,c,ρ⟩
  · rfl
  · by_cases shaped : validWord word = true
    · have received := receiver word shaped
      simp [NativeSenderOpening.reply, exchange, shaped, received]
    · have invalid : live (exchange C P n p word) = false :=
        Bool.eq_false_iff.mpr fun good => shaped (grammar word good)
      simp [NativeSenderOpening.reply, shaped, invalid]

private theorem wireExchange_history {j : ℕ} {s s' : WireState C} {reply word : Message}
    {validWord : Message → Bool} (mem : some (word,s') ∈ (wireExchange C live j s reply validWord).support) :
    validWord word = true ∧ s'.1 = s.1 ++ [(word,reply)] := by
  rw [wireExchange, PMF.mem_support_map_iff] at mem
  obtain ⟨out,_,reported⟩ := mem
  rcases out with _ | ⟨msg,c,ρ⟩
  · cases reported
  · by_cases accepted : validWord msg && live (s.1 ++ [(msg,reply)])
    · simp only [accepted, ite_true] at reported
      cases Option.some.inj reported
      exact ⟨(Bool.and_eq_true_iff.mp accepted).1,rfl⟩
    · simp [accepted] at reported

private def singleton (word : Message) : Bool := word.length == 1

/-- Two successive measured sends at a triangular pivot. The first is the
blank prompt, and the second is followed by the blank acknowledgment. -/
def wirePivot (j : ℕ) (s : WireState C) (row : Message) : PMF (Option (Message × WireState C)) :=
  (wireExchange C live j s row List.isEmpty).bind fun
    | none => PMF.pure none
    | some (_,s') => wireExchange C live (j+1) s' [] singleton

def wireSender (offset : ℕ) : Sender (WireState C) where
  reply position s row := wirePivot C live (offset + 2*position) s row

/-- The native execution on the receiver's fixed row tape, with the two
actual wire clocks per pivot and exact fine-outcome posteriors. -/
def wireReplay : (m k position j : ℕ) → Rows m k → WireState C →
    PMF (Option (PublicTranscript m k × WireState C))
  | 0, _, _, _, _, s => PMF.pure (some ((),s))
  | m+1, k, position, j, (row,tail), s =>
    (wireExchange C live j s (encodeRow position row) List.isEmpty).bind fun
      | none => PMF.pure none
      | some (_,s') => (wireExchange C live (j+1) s' [] singleton).bind fun
        | some ([b],s'') => (wireReplay m k (position+1) (j+2) tail s'').map
          (Option.map fun p => (((row,b),p.1),p.2))
        | _ => PMF.pure none

theorem wireReplay_history {m k position j : ℕ} {rows : Rows m k} {s s' : WireState C}
    {τ : PublicTranscript m k} (mem : some (τ,s') ∈ (wireReplay C live m k position j rows s).support) :
    s'.1 = s.1 ++ NativeHonestTree.exchanges position τ := by
  induction m generalizing position j s s' with
  | zero =>
    change some (τ,s') ∈ (PMF.pure (α := Option (PublicTranscript 0 k × WireState C))
      (some ((),s))).support at mem
    have eq : some (τ,s') = (some ((),s) : Option (PublicTranscript 0 k × WireState C)) := by
      simpa using mem
    have same : s' = s := congrArg Prod.snd (Option.some.inj eq)
    simp [same, NativeHonestTree.exchanges]
  | succ m ih =>
    rcases rows with ⟨row,tail⟩
    rw [wireReplay, PMF.mem_support_bind_iff] at mem
    obtain ⟨prompt,prompt_mem,h⟩ := mem
    rcases prompt with _ | ⟨word,mid⟩
    · simp at h
    · have ⟨blank,mid_history⟩ := wireExchange_history C live prompt_mem
      have empty : word = [] := List.isEmpty_iff.mp blank
      subst word
      rw [PMF.mem_support_bind_iff] at h
      obtain ⟨reply,reply_mem,finish⟩ := h
      rcases reply with _ | ⟨word,post⟩
      · simp at finish
      · have ⟨one,post_history⟩ := wireExchange_history C live reply_mem
        have width : word.length = 1 := of_decide_eq_true one
        rcases word with _ | ⟨b,rest⟩
        · simp at width
        have empty : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj width)
        subst rest
        rw [PMF.mem_support_map_iff] at finish
        obtain ⟨done,done_mem,eq⟩ := finish
        rcases done with _ | ⟨recent,last⟩
        · cases eq
        · change some (((row,b),recent),last) = some (τ,s') at eq
          cases eq
          calc
            _ = post.1 ++ NativeHonestTree.exchanges (position+1) recent := ih done_mem
            _ = _ := by simp [post_history, mid_history, NativeHonestTree.exchanges, List.append_assoc]

theorem wireSender_replay (offset m k position : ℕ) (rows : Rows m k) (s : WireState C) :
    (wireSender C live offset).replay m k position rows s =
      wireReplay C live m k position (offset + 2*position) rows s := by
  induction m generalizing position s with
  | zero => rfl
  | succ m ih =>
    rcases rows with ⟨row,tail⟩
    simp only [Sender.replay, Sender.bit, wireSender, wirePivot, wireReplay, PMF.bind_map,
      PMF.bind_bind, Function.comp_def]
    congr 1
    funext prompt
    rcases prompt with _ | ⟨_,s'⟩
    · simp only [PMF.pure_bind]
    · congr 1
      funext answer
      rcases answer with _ | ⟨word,s''⟩
      · rfl
      · rcases word with _ | ⟨b,rest⟩
        · rfl
        · rcases rest with _ | ⟨c,rest⟩
          · have clock : offset + 2*(position+1) = offset + 2*position+2 := by omega
            let tag : Option (PublicTranscript m k × WireState C) →
                Option (PublicTranscript (m+1) k × WireState C) :=
              Option.map fun p => (((row,b),p.1),p.2)
            change ((wireSender C live offset).replay m k (position+1) tail s'').map tag =
              (wireReplay C live m k (position+1) (offset+2*position+2) tail s'').map tag
            exact congrArg (PMF.map tag) ((ih (position+1) tail s'').trans
              (congrArg (fun j => wireReplay C live m k (position+1) j tail s'') clock))
          · rfl

theorem wireSender_run (offset m k position : ℕ) (s : WireState C) :
    (wireSender C live offset).run m k position s = (uniformRows k m).bind fun rows =>
      wireReplay C live m k position (offset + 2*position) rows s := by
  rw [Sender.run_eq_replay]
  simp only [wireSender_replay]

/-- The physical experiment, with the prefix law sampled before the new
native row tape. On success it still carries the original quantum state. -/
def wireAfterPrefix {H : Type} (offset m k position : ℕ) (μ : PMF (Option (H × WireState C))) :
    PMF (Option (H × (PublicTranscript m k × WireState C))) :=
  μ.bind fun
    | none => PMF.pure none
    | some (h,s) => ((NativeTape.Reader.rowTape m k).law.bind fun rows =>
        wireReplay C live m k position (offset + 2*position) rows s).map (Option.map (h, ·))

theorem wireAfterPrefix_eq {H : Type} (offset m k position : ℕ) (μ : PMF (Option (H × WireState C))) :
    wireAfterPrefix C live offset m k position μ = afterPrefix (wireSender C live offset) m k position μ := by
  rw [wireAfterPrefix, afterPrefix]
  congr 1
  funext p
  rcases p with _ | ⟨h,s⟩
  · rfl
  · rw [NativeTape.Reader.rowTape_law]
    exact congrArg (PMF.map (Option.map (h, ·))) (wireSender_run C live offset m k position s).symm

theorem wire_fixedSet_bounds {H : Type} (offset m k position : ℕ) (μ : PMF (Option (H × WireState C)))
    (Γ : H → Finset (Bits (k+m))) (meanBound twoBound : H → ℝ≥0∞)
    (classicalMean : ∀ h (a : Strategy m k), expect a.law (meanReward (Γ h)) ≤ meanBound h)
    (classicalTwo : ∀ h (a : Strategy m k), expect a.law (twoReward (Γ h)) ≤ twoBound h) :
    expect (wireAfterPrefix C live offset m k position μ) (prefixScore fun h => meanReward (Γ h)) ≤
        expect μ (fun p => p.elim 0 fun x => meanBound x.1) ∧
      expect (wireAfterPrefix C live offset m k position μ) (prefixScore fun h => twoReward (Γ h)) ≤
        expect μ (fun p => p.elim 0 fun x => twoBound x.1) := by
  rw [wireAfterPrefix_eq]
  exact fixedSet_bounds _ _ _ _ _ _ _ _ classicalMean classicalTwo

def prefixTwoTest {H X : Type} {m k : ℕ} (Γ : H → Finset (Bits (k+m))) :
    Option (H × (PublicTranscript m k × X)) → Bool
  | none => false
  | some (h,τ,_) => decide (2 ≤ compatibleCount (Γ h) τ)

theorem wire_hnorv_bounds {H : Type} (offset m k position : ℕ) (μ : PMF (Option (H × WireState C)))
    (Γ : H → Finset (Bits (k+m))) (c : ℝ) (classicalIH : ClassicalFixedSet m k c) :
    expect (wireAfterPrefix C live offset m k position μ) (prefixScore fun h => meanReward (Γ h)) ≤
        expect μ (fun p => p.elim 0 fun x => hnorvMean (Γ x.1)) ∧
      ((wireAfterPrefix C live offset m k position μ).map (prefixTwoTest Γ)) true ≤
        expect μ (fun p => p.elim 0 fun x => hnorvTwo c (Γ x.1)) := by
  have bounds := wire_fixedSet_bounds C live offset m k position μ Γ
    (fun h => hnorvMean (Γ h)) (fun h => hnorvTwo c (Γ h))
    (fun h => classicalIH.mean (Γ h)) (fun h => classicalIH.two_capped (Γ h))
  refine ⟨bounds.1, ?_⟩
  rw [← expect_indicator]
  have reward : (fun x : Option (H × (PublicTranscript m k × WireState C)) =>
      if prefixTwoTest Γ x then (1 : ℝ≥0∞) else 0) = prefixScore (fun h => twoReward (Γ h)) := by
    funext x
    rcases x with _ | ⟨h,τ,s⟩
    · rfl
    · simp [prefixTwoTest, prefixScore, twoReward]
  rw [reward]
  exact bounds.2

end Native

end
end OwfCommit.CausalIH
