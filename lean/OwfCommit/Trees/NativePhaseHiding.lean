import OwfCommit.Trees.NativeRootHiding
import OwfCommit.Binding.NativePublicSecurity

/-!
# Applying root hiding to the serialized phases

The first and second interfaces identify laws of the private index before
masking. Actual classical receiver transitions are kept in the replay.
-/

namespace OwfCommit.NativePhaseHiding

open ClassicalInteraction HonestOpening SharedHiding TwoPhaseCommitment TwoPhaseReplay
open NativeRootHiding SeededTreeHiding
open scoped BigOperators ENNReal

noncomputable section

def viewPush {C V : Type} [Fintype C] {k : ℕ} (K : C → V → ℝ)
    (p : C × Bits k → ℝ) (z : V × Bits k) : ℝ :=
  ∑ c, p (c,z.2) * K c z.1

private theorem viewPush_contracts {C V : Type} [Fintype C] [Fintype V] {k : ℕ}
    (K : C → V → ℝ) (hn : ∀ c v, 0 ≤ K c v) (hm : ∀ c, (∑ v, K c v) ≤ 1)
    (p q : C × Bits k → ℝ) :
    MaskHiding.totalVariation (viewPush K p) (viewPush K q) ≤ MaskHiding.totalVariation p q := by
  unfold MaskHiding.totalVariation viewPush
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ z : V × Bits k, ∑ c, |p (c,z.2) - q (c,z.2)| * K c z.1 :=
      Finset.sum_le_sum fun z _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq (by
        simp only [abs_mul, abs_of_nonneg (hn _ _)])
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type_right, ← Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ =>
        (mul_le_mul_of_nonneg_left (hm c) (abs_nonneg _)).trans_eq (mul_one _)

private theorem replace_push {C V : Type} [Fintype C] {k : ℕ} (K : C → V → ℝ)
    (p : C × Bits k → ℝ) :
    Root.replace (viewPush K p) = viewPush K (Root.replace p) := by
  funext z
  unfold Root.replace viewPush
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  dsimp only
  rw [← Finset.sum_mul]
  ring

/-- Reindex only the public view. A bit-independent uniform fallback does
not contribute distance, even when its public weights are nonuniform. -/
theorem transported {C V : Type} [Fintype C] [Fintype V] {k : ℕ}
    (K : C → V → ℝ) (hn : ∀ c v, 0 ≤ K c v) (hm : ∀ c, (∑ v, K c v) ≤ 1)
    (p : C × Bits k → ℝ) (fallback : V → ℝ) :
    let law := fun z => viewPush K p z + fallback z.1 / Fintype.card (Bits k)
    MaskHiding.totalVariation law (Root.replace law) ≤
      MaskHiding.totalVariation p (Root.replace p) := by
  dsimp only
  have replaceSum :
      Root.replace (fun z => viewPush K p z + fallback z.1 / Fintype.card (Bits k)) =
        fun z => viewPush K (Root.replace p) z + fallback z.1 / Fintype.card (Bits k) := by
    funext z
    change (∑ d : Bits k, (viewPush K p (z.1,d) + fallback z.1 / Fintype.card (Bits k))) /
      Fintype.card (Bits k) = _
    rw [Finset.sum_add_distrib, add_div]
    exact congrArg₂ (· + ·) (congrFun (replace_push K p) z)
      (congrFun (Root.replace_constant (k := k) (fun c => fallback c / Fintype.card (Bits k))) z)
  rw [replaceSum]
  convert viewPush_contracts K hn hm p (Root.replace p) using 1
  simp [MaskHiding.totalVariation]

private theorem replace_mass {V : Type} [Fintype V] {k : ℕ} (p : V × Bits k → ℝ) :
    (∑ z, Root.replace p z) = ∑ z, p z := by
  simp only [Fintype.sum_prod_type, Root.replace, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ (by positivity)

private def maskPermutation (n : ℕ) (bit : Bool) : Equiv.Perm (Bits (n+1)) where
  toFun d := maskBit d bit
  invFun d := maskBit d bit
  left_inv d := by
    funext i
    change xor (xor (d i) (if i.val = 0 then bit else false))
      (if i.val = 0 then bit else false) = d i
    cases h : (if i.val = 0 then bit else false) <;> cases hd : d i <;> rfl
  right_inv d := by
    funext i
    change xor (xor (d i) (if i.val = 0 then bit else false))
      (if i.val = 0 then bit else false) = d i
    cases h : (if i.val = 0 then bit else false) <;> cases hd : d i <;> rfl

def score {V : Type} [Fintype V] {k : ℕ} (p : V × Bits (k+1) → ℝ)
    (test : V → Bits (k+1) → ℝ) (b : Bool) : ℝ :=
  ∑ z, p z * test z.1 (maskBit z.2 b)

private theorem replaced_score {V : Type} [Fintype V] {k : ℕ} (p : V × Bits (k+1) → ℝ)
    (test : V → Bits (k+1) → ℝ) (b : Bool) :
    score (Root.replace p) test b = ∑ v, ∑ d, Root.replace p (v,d) * test v d := by
  unfold score
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  exact Equiv.sum_comp (maskPermutation k b) (fun d => Root.replace p (v,d) * test v d)

theorem maskedScore_le {V : Type} [Fintype V] {k : ℕ} (p : V × Bits (k+1) → ℝ)
    (test : V → Bits (k+1) → ℝ) (hTest : ∀ v d, test v d ∈ Set.Icc (0 : ℝ) 1) :
    |score p test false - score p test true| ≤
      2 * MaskHiding.totalVariation p (Root.replace p) := by
  have compare (b : Bool) : |score p test b - score (Root.replace p) test b| ≤
      MaskHiding.totalVariation p (Root.replace p) :=
    AdaptiveMask.tested_le p (Root.replace p) (replace_mass p).symm _
      (fun z => hTest z.1 (maskBit z.2 b))
  have same := (replaced_score p test false).trans (replaced_score p test true).symm
  calc
    _ ≤ |score p test false - score (Root.replace p) test false| +
        |score p test true - score (Root.replace p) test true| := by
      rw [same, abs_sub_comm (score p test true) _]
      exact abs_sub_le _ _ _
    _ ≤ _ := by linarith [compare false, compare true]

section ActualReplay

variable {H : Primitives} {input r₁ r₂ sender receiver : ℕ}
  (S : CopySetup H input) (T : TreeCode H input r₁ r₂ sender receiver)
  {messages : Finset Message} (Q : ReplyPolicy messages)

def finalScore (test : Outcome → ℝ) (publicTrace : Transcript) (word : Bits (input+1)) : ℝ :=
  exchange Q test publicTrace (List.ofFn word) (fun r =>
    test (publicTrace ++ [(List.ofFn word,r.val)],none))

theorem finalScore_range (test : Outcome → ℝ) (h : ∀ z, test z ∈ Set.Icc (0 : ℝ) 1)
    (publicTrace : Transcript) (word : Bits (input+1)) :
    finalScore Q test publicTrace word ∈ Set.Icc (0 : ℝ) 1 := by
  unfold finalScore exchange
  have range (o : Option (↥messages)) :
      (match o with
      | none => test (publicTrace,some (List.ofFn word))
      | some r => test (publicTrace ++ [(List.ofFn word,r.val)],none)) ∈ Set.Icc (0 : ℝ) 1 := by
    cases o <;> exact h _
  refine ⟨Finset.sum_nonneg (fun o _ => mul_nonneg (Q.nonneg _ _ o) (range o).1), ?_⟩
  exact (Finset.sum_le_sum fun o _ =>
    mul_le_of_le_one_right (Q.nonneg _ _ o) (range o).2).trans_eq (Q.total _ _)

def secondSend (p : Transcript) (s : Bits (S.senderCoins sender)) (t : Transcript) : Message :=
  (S.recordedFirst T p).elim [] (fun (_,f) => T.secondSend (S.senderTreeTape s) f t)

def secondIndex (p : Transcript) (s : Bits (S.senderCoins sender)) (t : Transcript) :
    Option (Bits (input+1)) :=
  (S.recordedFirst T p).map (fun (_,f) => T.secondPrivate (S.senderTreeTape s) f t)

private theorem play_sub {messages : Finset Message} (Q : ReplyPolicy messages)
    (send : Transcript → Message) (abort : Transcript → Message → ℝ)
    (k : ℕ) (f g : Transcript → ℝ) (t : Transcript) :
    play Q send abort k f t - play Q send abort k g t =
      play Q send (fun _ _ => 0) k (fun u => f u - g u) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [play, ← Finset.sum_sub_distrib, ← mul_sub]
    apply Finset.sum_congr rfl
    rintro (_ | r) _
    · simp
    · rw [ih]

private theorem weightedPrefix_length {messages : Finset Message} (Q : ReplyPolicy messages)
    (send : Transcript → Message) (k : ℕ) (t : Transcript) (p : ReplyPath (↥messages) k) :
    (weightedPrefix Q send k t p).2 = 0 ∨
      (weightedPrefix Q send k t p).1.length = t.length + k := by
  induction k generalizing t with
  | zero => right; simp [weightedPrefix]
  | succ k ih =>
    change Option (↥messages × ReplyPath (↥messages) k) at p
    rcases p with _ | ⟨a,p⟩
    · exact Or.inl rfl
    · obtain h | h := ih (t ++ [(send t,a.val)]) p
      · left; simp [weightedPrefix, h]
      · right
        simp only [weightedPrefix] at h ⊢
        simp only [List.length_append, List.length_singleton] at h
        omega

private theorem tail_diff (test : Outcome → ℝ) (s : Bits (S.senderCoins sender))
    (p : Transcript) :
    tail S T Q test false s p - tail S T Q test true s p =
      ∑ path : ReplyPath (↥messages) r₂,
        let w := weightedPrefix (shiftPolicy Q p) (secondSend S T p s) r₂ [] path
        w.2 * ((secondIndex S T p s w.1).elim 0 fun d =>
          finalScore Q test (p ++ w.1) (maskBit d false) -
            finalScore Q test (p ++ w.1) (maskBit d true)) := by
  let abort := fun t m => test (p ++ t,some m)
  let finish := fun t => test (p ++ t,none)
  let wire := fun b => tailWire T (S.recordedFirst T p) (S.senderTreeTape s) b
  let final := fun b => play (shiftPolicy Q p) (wire b) abort 1 finish
  have h (b : Bool) : tail S T Q test b s p =
      play (shiftPolicy Q p) (secondSend S T p s) abort r₂ (final b) [] := by
    unfold tail
    rw [play_append]
    apply play_sender_eq
    intro t _ ht
    have ht' : t.length < r₂ := by simpa using ht
    change wire b t = secondSend S T p s t
    cases h : S.recordedFirst T p with
    | none => simp [wire, tailWire, secondSend, h]
    | some f => simp [wire, tailWire, secondSend, h, ht']
  rw [h false, h true, play_sub, play_weightedPrefix]
  apply Finset.sum_congr rfl
  intro path _
  obtain hzero | hlen := weightedPrefix_length (shiftPolicy Q p) (secondSend S T p s) r₂ [] path
  · simp [hzero]
  · let w := weightedPrefix (shiftPolicy Q p) (secondSend S T p s) r₂ [] path
    have ht : w.1.length = r₂ := by simpa [w] using hlen
    change w.2 * (final false w.1 - final true w.1) =
      w.2 * ((secondIndex S T p s w.1).elim 0 fun d =>
        finalScore Q test (p ++ w.1) (maskBit d false) -
          finalScore Q test (p ++ w.1) (maskBit d true))
    cases hr : S.recordedFirst T p with
    | none =>
      have hw : wire false = wire true := by funext t; unfold wire; rw [hr]; rfl
      simp [final, hw, secondIndex, hr]
    | some f =>
      have hw (b : Bool) : wire b w.1 =
          List.ofFn (maskBit (T.secondPrivate (S.senderTreeTape s) f.2 w.1) b) := by
        simp [wire, tailWire, hr, ht]
      have hs (b : Bool) : final b w.1 = finalScore Q test (p ++ w.1)
          (maskBit (T.secondPrivate (S.senderTreeTape s) f.2 w.1) b) := by
        simp only [final, play, hw, finalScore, exchange, shiftPolicy, abort, finish, List.append_assoc]
        apply Finset.sum_congr rfl
        rintro (_ | r) _ <;> rfl
      simp only [hs, secondIndex, hr, Option.map_some, Option.elim_some]

abbrev SecondPath (messages : Finset Message) (r₁ r₂ : ℕ) :=
  ReplyPath (↥messages) r₁ × (↥messages × ↥messages × ↥messages) × ReplyPath (↥messages) r₂

structure Checkpoint (input : ℕ) where
  transcript : Transcript
  index : Option (Bits (input+1))
  weight : ℝ

/-- The second pre-mask checkpoint after the checked first opening,
including all actual transition weights and each completed second prefix. -/
def checkpoint (s : Bits (S.senderCoins sender)) (path : SecondPath messages r₁ r₂) :
    Checkpoint input :=
  let first := weightedPrefix Q (T.firstSend (S.senderTreeTape s)) r₁ [] path.1
  let key := path.2.1.1
  let br := path.2.1.2.1
  let ack := path.2.1.2.2
  let σ := S.sigma s
  let masked := maskWire T σ (S.senderTreeTape s) first.1
  let p₁ := first.1 ++ [(masked,key.val)]
  let hash := hashWire S σ key.val
  let p₂ := p₁ ++ [(hash,br.val)]
  let opening := List.ofFn σ ++ T.firstOpen (S.senderTreeTape s) first.1
  let p := p₂ ++ [(opening,ack.val)]
  let second := weightedPrefix (shiftPolicy Q p) (secondSend S T p s) r₂ [] path.2.2
  ⟨p ++ second.1, secondIndex S T p s second.1,
    if choice S key.val br.val = some true then
      first.2 * (Q.transition first.1 masked (some key) *
        (Q.transition p₁ hash (some br) *
          (Q.transition p₂ opening (some ack) * second.2)))
    else 0⟩

def SecondViews : Finset Transcript :=
  Finset.univ.image (fun a : Bits (S.senderCoins sender) × SecondPath messages r₁ r₂ =>
    (checkpoint S T Q a.1 a.2).transcript)

set_option maxHeartbeats 800000 in
def secondView (s : Bits (S.senderCoins sender)) (path : SecondPath messages r₁ r₂) :
    ↥(SecondViews S T Q) :=
  ⟨(checkpoint S T Q s path).transcript,
    Finset.mem_image.mpr ⟨(s,path), Finset.mem_univ _, rfl⟩⟩

/-- Joint law on the actual complete second transcript and its unmasked
private index, with the original mass of every first opening. -/
def secondLaw (z : ↥(SecondViews S T Q) × Bits (input+1)) : ℝ :=
  SharedHiding.mean fun s : Bits (S.senderCoins sender) => ∑ path : SecondPath messages r₁ r₂,
    let run := checkpoint S T Q s path
    if run.index = some z.2 ∧ secondView S T Q s path = z.1 then run.weight else 0

theorem secondLaw_expectation
    (f : ↥(SecondViews S T Q) → Bits (input+1) → ℝ) :
    (∑ z, secondLaw S T Q z * f z.1 z.2) =
      SharedHiding.mean (fun s : Bits (S.senderCoins sender) => ∑ path : SecondPath messages r₁ r₂,
        let run := checkpoint S T Q s path
        run.weight * (run.index.elim 0 (f (secondView S T Q s path)))) := by
  classical
  simp only [secondLaw, mul_comm _ (f _ _), ← mean_mul, ← mean_sum]
  apply mean_congr
  intro s
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro path _
  let d := (checkpoint S T Q s path).index
  let v := secondView S T Q s path
  change (∑ z : ↥(SecondViews S T Q) × Bits (input+1), f z.1 z.2 *
    (if d = some z.2 ∧ v = z.1 then (checkpoint S T Q s path).weight else 0)) = _
  cases hd : d with
  | none => simp [d] at hd; simp [hd, v]
  | some k =>
    have hd' : (checkpoint S T Q s path).index = some k := hd
    rw [Finset.sum_eq_single (v,k)]
    · simp [hd', v, mul_comm]
    · intro z _ hz
      have h : ¬ (some k = some z.2 ∧ v = z.1) := by
        rintro ⟨h₁,h₂⟩
        exact hz (Prod.ext h₂.symm (Option.some.inj h₁).symm)
      rw [ite_eq_right h, mul_zero]
    · simp

/-- The bit difference of the actual opening replay has a single final
masked exchange. Earlier aborts and malformed first openings cancel. -/
theorem openedGap_eq_score (test : Outcome → ℝ) :
    SharedHiding.mean (fun s : Bits (S.senderCoins sender) =>
      play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁
        (openedBranchGap S T Q test false true s) []) =
      score (secondLaw S T Q) (fun v => finalScore Q test v.val) false -
        score (secondLaw S T Q) (fun v => finalScore Q test v.val) true := by
  classical
  simp only [score, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [secondLaw_expectation S T Q (fun v d =>
    finalScore Q test v.val (maskBit d false) - finalScore Q test v.val (maskBit d true))]
  apply mean_congr
  intro s
  rw [play_weightedPrefix]
  simp only [SecondPath, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p₀ _
  simp only [openedBranchGap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro key _
  apply Finset.sum_congr rfl
  intro br _
  by_cases hb : choice S key.val br.val = some true
  · simp only [hb, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ack _
    rw [tail_diff]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro path _
    simp only [checkpoint, secondView, hb, ite_true, mul_assoc]
  · simp [checkpoint, hb]

end ActualReplay

/-- The concrete root evaluator on independent complete tapes. The selected
rate is the child collision induction input. -/
structure RootRun (N α childWidth : ℕ) (coin : Set.Icc (0 : ℝ) 1) where
  X : Type
  Y : Type
  M : Type
  S : Type
  [xFinite : Fintype X]
  [yFinite : Fintype Y]
  [mFinite : Fintype M]
  [mNonempty : Nonempty M]
  [sFinite : Fintype S]
  [sNonempty : Nonempty S]
  tapes : ChildTapes N X coin
  child : Fin N → InterleavedHiding.Protocol X Y M
  run : InterleavedHiding.Run child
  legal : run.valid
  hash : S → (Fin N → Y) → Bits α
  universal : UniformCollisions hash
  rounds : ℕ
  encoding : (S × Bits α) ≃ Bits (N + rounds)
  receiver : run.Path → Root.Receiver rounds N
  valid : ∀ t, Root.valid (receiver t)
  selected : ∀ i g, (child i).Attains (tapes.conditional i true) g →
    g ≤ (Real.sqrt ((2 : ℝ) ^ (childWidth - 1)))⁻¹

attribute [instance] RootRun.xFinite RootRun.yFinite RootRun.mFinite RootRun.mNonempty
  RootRun.sFinite RootRun.sNonempty

def RootRun.View {N α k : ℕ} {coin : Set.Icc (0 : ℝ) 1} (R : RootRun N α k coin) :=
  R.run.Path × InteractiveHashing.PublicTranscript R.rounds N

instance {N α k : ℕ} {coin : Set.Icc (0 : ℝ) 1} (R : RootRun N α k coin) :
    Fintype R.View := inferInstanceAs (Fintype
      (R.run.Path × InteractiveHashing.PublicTranscript R.rounds N))

def RootRun.law {N α k : ℕ} {coin : Set.Icc (0 : ℝ) 1} (R : RootRun N α k coin) :
    R.View × Bits N → ℝ :=
  rootLaw R.run R.tapes.law R.hash R.encoding R.receiver

/-- Kernel identification on the actual unmasked array, with a separately
sampled uniform fallback visible through its total mass. -/
structure WireReplay {C V : Type} [Fintype C] [Fintype V] {k : ℕ} (root : C × Bits k → ℝ)
    (wire : V × Bits k → ℝ) where
  kernel : C → V → ℝ
  nonneg : ∀ c v, 0 ≤ kernel c v
  total : ∀ c, (∑ v, kernel c v) ≤ 1
  fallback : V → ℝ
  fallback_nonneg : ∀ v, 0 ≤ fallback v
  replay : ∀ z, wire z = viewPush kernel root z + fallback z.1 / Fintype.card (Bits k)

/-- Identify native views by a deterministic partial wire encoding.
Rows outside the completed wire support carry zero through this encoding. -/
def WireReplay.ofPublicMap {C V : Type} [Fintype C] [Fintype V] [DecidableEq V] {k : ℕ}
    {root : C × Bits k → ℝ} {wire : V × Bits k → ℝ} (encode : C → Option V)
    (fallback : V → ℝ) (hn : ∀ v, 0 ≤ fallback v)
    (row : ∀ z, wire z =
      (∑ c, if encode c = some z.1 then root (c,z.2) else 0) +
        fallback z.1 / Fintype.card (Bits k)) : WireReplay root wire := by
  classical
  refine ⟨fun c v => if encode c = some v then 1 else 0, ?_, ?_, fallback, hn, ?_⟩
  · intro c v
    split_ifs <;> norm_num
  · intro c
    cases encode c <;> simp
  · intro z
    simpa only [viewPush, mul_ite, mul_one, mul_zero] using row z

theorem WireReplay.hides {C V : Type} [Fintype C] [Fintype V] {k : ℕ}
    {root : C × Bits k → ℝ} {wire : V × Bits k → ℝ} (A : WireReplay root wire) :
    MaskHiding.totalVariation wire (Root.replace wire) ≤
      MaskHiding.totalVariation root (Root.replace root) := by
  rw [funext A.replay]
  exact transported A.kernel A.nonneg A.total root A.fallback

def delta : ℝ := 1 / 14

section PhaseData

variable {H : Primitives} {input r₁ r₂ sender receiver : ℕ}
  (S : CopySetup H input) (T : TreeCode H input r₁ r₂ sender receiver)
  {messages : Finset Message} (Q : ReplyPolicy messages)

structure FirstEvidence where
  childWidth : ℕ
  coin : Set.Icc (0 : ℝ) 1
  covered : delta ≤ coin
  width : childWidth ≤ input+1
  entropy : (120 : ℝ) ≤ delta * childWidth
  root : RootRun (input+1) (firstWidth (input+1) childWidth coin delta) childWidth coin
  wire : WireReplay root.law (firstPrior T Q)

structure SecondEvidence where
  childWidth : ℕ
  firstCoin : Set.Icc (0 : ℝ) 1
  secondCoin : Set.Icc (0 : ℝ) 1
  firstCovered : delta ≤ firstCoin
  covered : 1 - firstCoin + delta ≤ secondCoin
  width : childWidth ≤ input+1
  entropy : (120 : ℝ) ≤ delta * childWidth
  root : RootRun (input+1) (secondWidth (input+1) childWidth firstCoin delta) childWidth secondCoin
  wire : WireReplay root.law (secondLaw S T Q)

theorem FirstEvidence.hides (A : FirstEvidence T Q) :
    MaskHiding.totalVariation (firstPrior T Q) (AdaptiveMask.ideal (firstViewMass T Q)) ≤
      badError (input+1) delta + entropyError (input+1) := by
  change MaskHiding.totalVariation (firstPrior T Q) (Root.replace (firstPrior T Q)) ≤ _
  exact A.wire.hides.trans (phase_one A.root.run A.root.legal A.coin A.root.tapes A.covered
    A.width A.entropy A.root.hash A.root.universal A.root.encoding A.root.receiver A.root.valid A.root.selected)

theorem SecondEvidence.hides (A : SecondEvidence S T Q) (test : Outcome → ℝ)
    (hTest : ∀ z, test z ∈ Set.Icc (0 : ℝ) 1) :
    |SharedHiding.mean (fun s : Bits (S.senderCoins sender) =>
      play Q (T.firstSend (S.senderTreeTape s)) (fun _ _ => 0) r₁
        (openedBranchGap S T Q test false true s) [])| ≤
      2 * (badError (input+1) delta + entropyError (input+1)) := by
  rw [openedGap_eq_score]
  refine (maskedScore_le (secondLaw S T Q) _ (fun v d => finalScore_range Q test hTest v.val d)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact A.wire.hides.trans (phase_two A.root.run A.root.legal A.firstCoin A.secondCoin A.root.tapes
    A.firstCovered A.covered A.width A.entropy A.root.hash A.root.universal A.root.encoding
    A.root.receiver A.root.valid A.root.selected)

end PhaseData

open Filter TreeArgument

/-- The two computed experiments at one scheduled width and threshold. -/
structure AtCopy (T : Schedule) (F : NativeTargetHash.Family) (n : ℕ)
    (i : Fin (T.componentsPred n+1)) (j : Fin (T.repetitionsPred n+1)) : Prop where
  width : T.inputPred n+1 = F.targetHashGame.width n
  first : ∀ {messages : Finset Message} (Q : ReplyPolicy messages),
    Nonempty (FirstEvidence (T.tree n i j) Q)
  second : ∀ {messages : Finset Message} (Q : ReplyPolicy messages),
    Nonempty (SecondEvidence (T.setup n) (T.tree n i j) Q)

theorem AtCopy.phases {T F n i j} (A : AtCopy T F n i j) : TreePhaseBounds T F n i j where
  first Q := by
    obtain ⟨B⟩ := A.first Q
    simpa only [treeErrorReal_eq, ← A.width, delta] using B.hides
  second Q test hTest := by
    obtain ⟨B⟩ := A.second Q
    simpa only [treeErrorReal_eq, ← A.width, delta] using
      SecondEvidence.hides (T.setup n) (T.tree n i j) Q B test hTest

theorem goodTree {d : ℕ → ℕ} {f : FunctionFamily d} {T : Schedule}
    {F : NativeTargetHash.Family} {depth : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, TreeThresholds (f n) (depth n) →
      ∃ i : Fin (T.componentsPred n+1), ∀ j, AtCopy T F n i j) :
    ∀ᶠ n in atTop, TreeThresholds (f n) (depth n) →
      ∃ i : Fin (T.componentsPred n+1), ∀ j, TreePhaseBounds T F n i j :=
  h.mono fun _ pick thresholds =>
    let ⟨i, proof⟩ := pick thresholds
    ⟨i, fun j => (proof j).phases⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation

/-- The native security construction with measured wire laws and local
collision estimates in place of an assumed tree hiding bound. -/
structure Construction {d : ℕ → ℕ} (M : ComputationModel d) (B : SenderSemantics)
    (f : FunctionFamily d) (T : Schedule) (F : NativeTargetHash.Family) where
  efficient : B.execution.uniformClassicalP (protocol T)
  depth : ℕ → ℕ
  normal : ∀ᶠ n in atTop, T.copies.normal n = true
  repetitions : ∀ᶠ n in atTop, T.copies.repetitionsPred n + 1 = SequentialSoundness.logSquaredRounds n
  maskInputWidth : ∀ n, 1 ≤ n → T.inputPred n + 1 = F.width n
  maskOutputWidth : ∀ n, 1 ≤ n → (T.setup n).outputWidth = F.outputWidth n
  maskUniversal : ∀ n, 1 ≤ n → MaskHiding.TwoUniversal (TwoPhaseReplay.packetBitHash (T.setup n))
  baseReduction : NativeTargetHash.ClassicalTargetReduction F M f
  good : ∀ᶠ n in atTop, TreeThresholds (f n) (depth n) →
    ∃ i : Fin (T.componentsPred n+1), ∀ j, AtCopy T F n i j
  bind : ∀ (A : B.execution.Attack) (sign : Bool) (k : ℕ), Nonempty
    (NativePublicSecurity.Reduction M F.targetHashGame f T (fun n =>
      let t := B.execution.openingTest (protocol T) A n
      orient sign (t.shareGapSum (protocol T) n (T.copies.honestOpening.shareLabels t n))) k)

def Construction.native {d M B f T F} (C : Construction (d := d) M B f T F) :
    NativePublicSecurity.Construction M B f T F where
  efficient := C.efficient
  depth := C.depth
  normal := C.normal
  repetitions := C.repetitions
  maskInputWidth := C.maskInputWidth
  maskOutputWidth := C.maskOutputWidth
  maskUniversal := C.maskUniversal
  baseReduction := C.baseReduction
  goodTree := goodTree C.good
  bind := C.bind

theorem commitment {d M B f T F} (hf : IsPostQuantumOWF (d := d) M f)
    (C : Construction M B f T F) :
    B.execution.uniformClassicalP (protocol T) ∧ PerfectlyCorrect (protocol T) ∧
      StatisticallyHiding B.execution (protocol T) ∧ CollapseBinding B.execution (protocol T) :=
  NativePublicSecurity.commitment hf C.native

theorem commitment_of_construction {d : ℕ → ℕ} (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ T F, Nonempty (Construction M B f T F)) : MainClaim M B.execution := by
  apply NativePublicSecurity.commitment_of_construction
  intro f p lengths
  obtain ⟨T,F,C⟩ := build f p lengths
  exact ⟨T,F,C.map Construction.native⟩

theorem argument {K R} (D : WitnessPreservingReduction K R) {d M B f T F}
    (hf : IsPostQuantumOWF (d := d) M f) (C : Construction M B f T F)
    (U : ProverInstruments.Family R) (L : CircuitSoundness.Compilation D U B.execution (protocol T))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (protocol T))
    {H : HonestClocks} (honest : HonestAccounting D (protocol T) H) :
    CertifiedArgument.Conclusion D U B.execution H (protocol T) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  NativePublicSecurity.argument D hf C.native U L N backend honest

end

end OwfCommit.NativePhaseHiding
