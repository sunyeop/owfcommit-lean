import OwfCommit.Trees.NativeSubtreeHiding

/-! Compile one native triangular node into the finite interleaving model. -/

namespace OwfCommit.NodeProtocol

open ClassicalInteraction InteractiveHashing InterleavedHiding NativeHonestTree
open NativeSubtreeHiding (WireWord)
open SeededTreeHiding
open scoped Classical

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Root.Receiver PublicTranscript

variable {X : Type} [Fintype X] {bound : ℕ}

private def blank (bound : ℕ) : WireWord bound := WireWord.encode bound []

private def bit (bound : ℕ) (c : Bool) : WireWord bound := WireWord.encode bound [c]

@[simp] private theorem wire_blank (bound : ℕ) : WireWord.wire (blank bound) = [] :=
  WireWord.wire_encode [] (by simp)

@[simp] private theorem wire_bit (room : 1 ≤ bound) (c : Bool) : WireWord.wire (bit bound c) = [c] :=
  WireWord.wire_encode [c] (by simpa using room)

private theorem bit_injective (room : 1 ≤ bound) : Function.Injective (bit bound) := by
  intro c d h
  simpa [wire_bit room] using congrArg WireWord.wire h

private def afterAnswer {Y : Type} (next : Protocol X Y (WireWord bound))
    (answer ack : WireWord bound) : Protocol X Y (WireWord bound) :=
  if (WireWord.wire answer).length = 1 ∧ WireWord.wire ack = [] then next else .abort

private def respond {Y : Type} {n : ℕ} (label : X → Bits (n+1)) (row : Bits n)
    (next : Protocol X Y (WireWord bound)) : Protocol X Y (WireWord bound) :=
  .send (fun x => bit bound (innerProduct (cons true row) (label x)))
    (fun answer => .receive (afterAnswer next answer))

private def afterRow {Y : Type} (n position : ℕ)
    (next : Bits n → Protocol X Y (WireWord bound))
    (prompt reply : WireWord bound) : Protocol X Y (WireWord bound) :=
  if WireWord.wire prompt = [] then
    (decodeRow n position (WireWord.wire reply)).elim .abort next
  else .abort

/-- Each pivot is a blank prompt with a checked row, followed by the actual
one-bit inner product and a checked blank acknowledgment. -/
def protocol (k : ℕ) : (m position : ℕ) → (X → Bits (k+m)) → Protocol X (Bits k) (WireWord bound)
  | 0, _, label => .done label
  | m+1, position, label =>
    .send (fun _ => blank bound) (fun prompt => .receive
      (afterRow (k+m) position (fun row => respond label row
        (protocol k m (position+1) (fun x => Fin.tail (label x)))) prompt))

private theorem attains_abort {Y M : Type} [Fintype Y] [Fintype M] [Nonempty M] {p : X → ℝ} {g : ℝ}
    (h : (Protocol.abort : Protocol X Y M).Attains p g) : g = 0 := by cases h; rfl

private theorem attains_receive {Y M : Type} [Fintype Y] [Fintype M] [Nonempty M]
    {next : M → Protocol X Y M} {p : X → ℝ} {g : ℝ}
    (h : (Protocol.receive next).Attains p g) : ∃ a, (next a).Attains p g := by
  cases h with | receive _ _ a _ h => exact ⟨a,h⟩

private theorem attains_send {Y M : Type} [Fintype Y] [Fintype M] [Nonempty M]
    {msg : X → M} {next : M → Protocol X Y M} {p : X → ℝ} {g : ℝ}
    (h : (Protocol.send msg next).Attains p g) :
    ∃ score : M → ℝ, g = ∑ a, score a ∧ ∀ a, (next a).Attains (restrict msg a p) (score a) := by
  cases h with | send _ _ _ score h => exact ⟨score,rfl,h⟩

private theorem attains_zero {Y M : Type} [Fintype Y] [Fintype M] [Nonempty M]
    (P : Protocol X Y M) {g : ℝ} (h : P.Attains (fun _ => 0) g) : g = 0 := by
  induction P generalizing g with
  | done out => cases h; simp [sqrtCollision, push]
  | abort => exact attains_abort h
  | receive _ ih => obtain ⟨a,h⟩ := attains_receive h; exact ih a h
  | send msg _ ih =>
    obtain ⟨z,rfl,branches⟩ := attains_send h
    apply Finset.sum_eq_zero
    intro a _
    have zero : restrict msg a (fun _ => 0) = fun _ => 0 := by funext x; simp [restrict]
    exact ih a (zero ▸ branches a)

private def reject (k : ℕ) : (m : ℕ) → Root.Receiver m k
  | 0 => 0
  | m+1 => (fun _ => 0, fun _ _ => reject k m)

private theorem reject_valid (k m : ℕ) : Root.valid (reject k m) := by
  induction m with
  | zero => change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; norm_num
  | succ m ih =>
    change (∀ _ : Bits (k+m), (0 : ℝ) ≤ 0) ∧ (∑ _ : Bits (k+m), (0 : ℝ)) ≤ 1 ∧
      ∀ (_ : Bits (k+m)) (_ : Bool), Root.valid (reject k m)
    simp [ih]

private theorem reject_collision {k m : ℕ} (p : Bits (k+m) → ℝ) : Root.collision (reject k m) p = 0 := by
  unfold Root.collision
  apply Finset.sum_eq_zero
  intro t _
  cases m with
  | zero => simp [reject, Root.weight, sqrtCollision]
  | succ m =>
    change (Bits (k+m) × Bool) × PublicTranscript m k at t
    obtain ⟨⟨row,c⟩,t⟩ := t
    simp [reject, Root.weight, sqrtCollision]

private def selectRow {k m : ℕ} (row : Bits (k+m)) (next : Bool → Root.Receiver m k) :
    Root.Receiver (m+1) k :=
  (fun r => if r = row then 1 else 0, fun _ c => next c)

private theorem selectRow_valid {k m : ℕ} (row : Bits (k+m)) (next : Bool → Root.Receiver m k)
    (valid : ∀ c, Root.valid (next c)) : Root.valid (selectRow row next) := by
  change (∀ r : Bits (k+m), 0 ≤ (if r = row then (1 : ℝ) else 0)) ∧
    (∑ r : Bits (k+m), if r = row then (1 : ℝ) else 0) ≤ 1 ∧ ∀ (_ : Bits (k+m)) c, Root.valid (next c)
  exact ⟨fun r => by split <;> norm_num, by simp, fun _ c => valid c⟩

private theorem selectRow_collision {k m : ℕ} (row : Bits (k+m)) (next : Bool → Root.Receiver m k)
    (p : Bits (k+m+1) → ℝ) :
    Root.collision (selectRow row next) p = ∑ c, Root.collision (next c) (Root.slice row c p) := by
  unfold Root.collision
  change (∑ t : (Bits (k+m) × Bool) × PublicTranscript m k,
    sqrtCollision (fun d : Bits k => Root.weight (selectRow row next) t *
      p (lookup (m := m+1) (k := k) t d))) = _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single row]
  · simp [selectRow, Root.weight, lookup, Root.slice]
  · intro r _ ne
    simp [selectRow, Root.weight, ne, sqrtCollision]
  · simp

private theorem push_answer {k m : ℕ} (room : 1 ≤ bound) (label : X → Bits (k+m+1))
    (row : Bits (k+m)) (c : Bool) (p : X → ℝ) :
    push (fun x => Fin.tail (label x))
      (restrict (fun x => bit bound (innerProduct (cons true row) (label x))) (bit bound c) p) =
      Root.slice row c (push label p) := by
  ext z
  simp only [push, restrict, Root.slice, (bit_injective room).eq_iff]
  apply Finset.sum_congr rfl
  intro x _
  have compatible : Fin.tail (label x) = z ∧ innerProduct (cons true row) (label x) = c ↔
      label x = cons (xor c (innerProduct row z)) z := by
    constructor
    · rintro ⟨tail,answer⟩
      rw [← answer, innerProduct]
      simp [← tail]
    · intro h
      rw [h]
      simp [innerProduct]
  rw [← compatible]
  by_cases h : Fin.tail (label x) = z <;> simp [h]

omit [Fintype X] in
private theorem send_only_bit (room : 1 ≤ bound)
    (answer : X → Bool) (score : WireWord bound → ℝ)
    (zero : ∀ a, (∀ x, bit bound (answer x) ≠ a) → score a = 0) :
    (∑ a, score a) = ∑ c, score (bit bound c) := by
  let bits : Bool ↪ WireWord bound := ⟨bit bound, bit_injective room⟩
  calc
    _ = ∑ a ∈ Finset.univ.map bits, score a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ notBit
      apply zero
      intro x ha
      exact notBit (Finset.mem_map.mpr ⟨answer x, Finset.mem_univ _, ha⟩)
    _ = _ := by rw [Finset.sum_map]; rfl

/-- Each deterministic receiver on the finite exchange protocol induces an
adaptive triangular receiver with precisely the same collision score. -/
theorem attains_receiver (room : 1 ≤ bound) (k m position : ℕ) (label : X → Bits (k+m))
    (p : X → ℝ) (g : ℝ) (h : (protocol (bound := bound) k m position label).Attains p g) :
    ∃ R : Root.Receiver m k, Root.valid R ∧ Root.collision R (push label p) = g := by
  induction m generalizing position p g with
  | zero =>
    change (Protocol.done label : Protocol X (Bits k) (WireWord bound)).Attains p g at h
    cases h
    refine ⟨(1 : ℝ), by change 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1; norm_num, ?_⟩
    simp [Root.collision, Root.weight, lookup]
  | succ m ih =>
    unfold protocol at h
    obtain ⟨promptScore, rfl, promptH⟩ := attains_send h
    have blankTotal : (∑ a, promptScore a) = promptScore (blank bound) := by
      apply Finset.sum_eq_single (blank bound)
      · intro a _ ha
        obtain ⟨r, hr⟩ := attains_receive (promptH a)
        have wne : WireWord.wire a ≠ [] := by
          rw [← wire_blank bound]
          exact fun eq => ha (WireWord.wire.injective eq)
        exact attains_abort (by simpa [afterRow, wne] using hr)
      · simp
    rw [blankTotal]
    obtain ⟨r, hr⟩ := attains_receive (promptH (blank bound))
    cases decoded : decodeRow (k+m) position (WireWord.wire r) with
    | none =>
      have score : promptScore (blank bound) = 0 := attains_abort (by simpa [afterRow, decoded] using hr)
      exact ⟨reject k (m+1), reject_valid k (m+1), (reject_collision _).trans score.symm⟩
    | some row =>
      let tail : Protocol X (Bits k) (WireWord bound) :=
        protocol k m (position+1) (fun x => Fin.tail (label x))
      have restrictBlank : restrict (fun _ => blank bound) (blank bound) p = p := by
        funext x
        simp [restrict]
      have step : (respond label row tail).Attains p (promptScore (blank bound)) := by
        simpa [afterRow, decoded, restrictBlank, tail] using hr
      obtain ⟨answerScore, total, answerH⟩ := attains_send step
      have answerTotal := send_only_bit room (fun x => innerProduct (cons true row) (label x)) answerScore
        (fun a impossible => by
          have zero : restrict (fun x => bit bound (innerProduct (cons true row) (label x))) a p =
              fun _ => 0 := by funext x; simp [restrict, impossible]
          exact attains_zero _ (zero ▸ answerH a))
      have continuations (c : Bool) : ∃ R : Root.Receiver m k, Root.valid R ∧
          Root.collision R (Root.slice row c (push label p)) = answerScore (bit bound c) := by
        obtain ⟨ack, hack⟩ := attains_receive (answerH (bit bound c))
        by_cases good : WireWord.wire ack = []
        · rw [← push_answer room label row c p]
          apply ih
          simpa [afterAnswer, wire_bit room, good, tail] using hack
        · have score : answerScore (bit bound c) = 0 :=
            attains_abort (by simpa [afterAnswer, good] using hack)
          exact ⟨reject k m, reject_valid k m, (reject_collision _).trans score.symm⟩
      choose next valid scores using continuations
      refine ⟨selectRow row next, selectRow_valid row next valid, ?_⟩
      rw [selectRow_collision, total, answerTotal]
      exact Finset.sum_congr rfl fun c _ => scores c

/-- A native node reads exactly its input and its own independent seed. -/
abbrev Tape (N : NodeSpec) := Bits N.inputWidth × Bits N.seedWidth

def prior (N : NodeSpec) (p : Bits N.inputWidth → ℝ) : Tape N → ℝ :=
  fun x => p x.1 / Fintype.card (Bits N.seedWidth)

def nativeOn (N : NodeSpec) (read : X → Tape N) : Protocol X (Bits N.outputWidth) (WireWord bound) :=
  protocol N.outputWidth N.challenges 0 (fun x => N.label (read x).1 (read x).2)

def native (N : NodeSpec) : Protocol (Tape N) (Bits N.outputWidth) (WireWord (7*N.inputWidth)) :=
  nativeOn N id

private theorem native_room (N : NodeSpec) : 1 ≤ 7*N.inputWidth := by
  have := N.outputFit
  omega

private theorem push_comp {T Y : Type} [Fintype T] (f : T → Y) (read : X → T) (law : X → ℝ) :
    push (f ∘ read) law = push f (push read law) := by
  funext y
  unfold push
  simp_rw [Function.comp_apply, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  symm
  rw [Finset.sum_eq_single (read x)]
  · simp
  · intro t _ ne
    simp [Ne.symm ne]
  · simp

/-- The standalone collision bound also applies when a larger private tape
provides the node's input and independent seed. -/
theorem nativeOn_attains (room : 1 ≤ bound) (N : NodeSpec) (outPos : 0 < N.outputWidth)
    (p : Bits N.inputWidth → ℝ)
    (nonneg : ∀ x, 0 ≤ p x) (mass : ∑ x, p x ≤ 1)
    (slack : 0 < N.hashWidth → sqrtCollision p ≤ (Real.sqrt (8 * (2 : ℝ)^N.hashWidth))⁻¹)
    (read : X → Tape N) (law : X → ℝ) (law_eq : push read law = prior N p)
    (g : ℝ) (h : (nativeOn (bound := bound) N read).Attains law g) : g ≤ NativeNodeHiding.weakRate N.outputWidth := by
  let label := fun x : Tape N => N.label x.1 x.2
  obtain ⟨R,valid,score⟩ := attains_receiver room N.outputWidth N.challenges 0 (label ∘ read) law g h
  have score' : Root.collision R (NativeNodeHiding.labelPrior N p) = g := by
    have weights : NativeNodeHiding.labelPrior N p = push label (prior N p) :=
      funext (NativeNodeHiding.labelPrior_actual N p)
    rwa [push_comp, law_eq, ← weights] at score
  rw [← score']
  by_cases zero : N.hashWidth = 0
  · have stronger := NativeNodeHiding.nodeZero N zero (fun _ : Unit => p) (fun _ => nonneg)
      (by simpa only [Fintype.sum_unique] using mass) (fun _ => R) (fun _ => valid)
    simp only [Fintype.sum_unique] at stronger
    refine stronger.trans ?_
    unfold NativeNodeHiding.weakRate
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)))
  · have limit := NativeNodeHiding.nodeBound N (fun _ : Unit => p) (fun _ => nonneg)
      (by simpa only [Fintype.sum_unique] using mass)
      (by simpa only [Fintype.sum_unique] using slack (Nat.pos_of_ne_zero zero)) (fun _ => R) (fun _ => valid)
    simpa only [Fintype.sum_unique, NativeNodeHiding.rate_eq outPos] using limit

/-- The standalone collision bound for any deterministic receiver acting on
the real native node's finite wire protocol. -/
theorem native_attains (N : NodeSpec) (outPos : 0 < N.outputWidth) (p : Bits N.inputWidth → ℝ)
    (nonneg : ∀ x, 0 ≤ p x) (mass : ∑ x, p x ≤ 1)
    (slack : 0 < N.hashWidth → sqrtCollision p ≤ (Real.sqrt (8 * (2 : ℝ)^N.hashWidth))⁻¹)
    (g : ℝ) (h : (native N).Attains (prior N p) g) : g ≤ NativeNodeHiding.weakRate N.outputWidth := by
  have weights : push id (prior N p) = prior N p := by funext x; simp [push, eq_comm]
  exact nativeOn_attains (native_room N) N outPos p nonneg mass slack id (prior N p) weights g h

private theorem uniform_image {A B : Type} [Fintype A] (s : Finset A) (e : A ↪ B) :
    push e (NativeNodeHiding.uniformOn s) = NativeNodeHiding.uniformOn (s.map e) := by
  funext y
  by_cases inImage : y ∈ s.map e
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp inImage
    unfold push
    rw [Finset.sum_eq_single x]
    · simp [NativeNodeHiding.uniformOn, hx]
    · intro x' _ ne
      simp [e.injective.ne ne]
    · simp
  · rw [NativeNodeHiding.uniformOn, ite_eq_right inImage]
    unfold push
    apply Finset.sum_eq_zero
    intro x _
    by_cases mem : x ∈ s
    · have ne : e x ≠ y := fun h => inImage (Finset.mem_map.mpr ⟨x,mem,h⟩)
      simp [ne]
    · simp [NativeNodeHiding.uniformOn, mem]

private theorem uniform_mass {A : Type} [Fintype A] (s : Finset A) :
    (∑ x, NativeNodeHiding.uniformOn s x) ≤ 1 := by
  unfold NativeNodeHiding.uniformOn
  have filter : (Finset.univ.filter fun x => x ∈ s) = s := by ext x; simp
  rw [← Finset.sum_filter, filter]
  by_cases empty : s.card = 0 <;> simp [nsmul_eq_mul, empty]

private theorem uniform_attains (N : NodeSpec) (outPos : 0 < N.outputWidth)
    (s : Finset (Bits N.inputWidth)) (enough : 0 < N.hashWidth → 8 * (2 : ℝ)^N.hashWidth ≤ s.card)
    (g : ℝ) (h : (native N).Attains (prior N (NativeNodeHiding.uniformOn s)) g) :
    g ≤ NativeNodeHiding.weakRate N.outputWidth := by
  have nonneg (x : Bits N.inputWidth) : 0 ≤ NativeNodeHiding.uniformOn s x := by
    unfold NativeNodeHiding.uniformOn
    split <;> positivity
  have mass := uniform_mass s
  apply native_attains N outPos _ nonneg mass _ g h
  intro active
  let cap := 8 * (2 : ℝ)^N.hashWidth
  have capPos : 0 < cap := by dsimp [cap]; positivity
  have each (x : Bits N.inputWidth) : NativeNodeHiding.uniformOn s x ≤ cap⁻¹ := by
    unfold NativeNodeHiding.uniformOn
    split
    · simp only [← one_div]
      exact one_div_le_one_div_of_le capPos (enough active)
    · exact inv_nonneg.mpr capPos.le
  change sqrtCollision (NativeNodeHiding.uniformOn s) ≤ (Real.sqrt cap)⁻¹
  rw [← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ x, cap⁻¹ * NativeNodeHiding.uniformOn s x :=
      Finset.sum_le_sum fun x _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (each x) (nonneg x)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (inv_nonneg.mpr capPos.le) mass

/-- The standalone second-source score after conditioning the hidden source
on a heavy image, with a fresh seed and the actual native wire protocol. -/
theorem sourceSecondFiber_attains (N : NodeSpec) {n u cut L : ℕ} (f : Bits n → Bits u) (y : Bits u)
    (e : Bits n ↪ Bits N.inputWidth) (range : cut ≤ n)
    (heavy : 1 / (2 : ℝ)^cut ≤ SourceBucket.imageMass f y) (outPos : 0 < N.outputWidth)
    (width : N.hashWidth = n - cut - (2*L+4)) (g : ℝ)
    (h : (native N).Attains (prior N (push e (NativeNodeHiding.uniformOn (NativeNodeHiding.sourceFiber f y)))) g) :
    g ≤ NativeNodeHiding.weakRate N.outputWidth := by
  rw [uniform_image] at h
  apply uniform_attains N outPos _ _ g h
  intro active
  rw [Finset.card_map]
  have exponent : N.hashWidth+3 ≤ n-cut := by omega
  calc
    _ = (2 : ℝ)^(N.hashWidth+3) := by rw [pow_add]; ring
    _ ≤ (2 : ℝ)^(n-cut) := pow_le_pow_right₀ (by norm_num) exponent
    _ ≤ _ := NativeNodeHiding.fiberCard f y range heavy

/-- The actual positive first-source opening determines the conditional
source law used by the standalone second-source protocol. -/
theorem sourceSecond_attains (N₁ N₂ : NodeSpec) {n cut L : ℕ} (f : Bits n → Bits N₁.inputWidth)
    (e : Bits n ↪ Bits N₂.inputWidth) (y : Bits N₁.inputWidth) (range : cut ≤ n) (outPos : 0 < N₂.outputWidth)
    (width : N₂.hashWidth = n - cut - (2*L+4)) (seed : Bits N₁.seedWidth)
    (t : PublicTranscript N₁.challenges N₁.outputWidth) (d : Bits N₁.outputWidth)
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (positive : 0 < ∑ x, NativeNodeHiding.firstOpenWeight N₁ (cut := cut) f y seed t d Q pre x) (g : ℝ)
    (h : (native N₂).Attains (prior N₂ (push e (NativeNodeHiding.normalize
      (NativeNodeHiding.firstOpenWeight N₁ (cut := cut) f y seed t d Q pre)))) g) :
    g ≤ NativeNodeHiding.weakRate N₂.outputWidth := by
  have heavy := NativeNodeHiding.firstOpenWeight_heavy N₁ f y seed t d Q pre positive
  rw [NativeNodeHiding.firstPosterior N₁ f y heavy seed t d Q pre positive] at h
  exact sourceSecondFiber_attains N₂ f y e range heavy outPos width g h

inductive Observation (Y : Type)
  | send (word : Message)
  | done (output : Y)
  | abort

/-- Read a protocol on one sender tape and the words observed on the real wire. -/
def observe {Y : Type} (x : X) : Protocol X Y (WireWord bound) → List Message → Observation Y
  | .done out, [] => .done (out x)
  | .send msg _, [] => .send (WireWord.wire (msg x))
  | .send msg next, a :: tail =>
    if a = WireWord.wire (msg x) then observe x (next (msg x)) tail else .abort
  | .receive next, b :: tail =>
    if b.length ≤ bound then observe x (next (WireWord.encode bound b)) tail else .abort
  | _, _ => .abort

def flattenWire : Transcript → List Message
  | [] => []
  | (a,b) :: rest => a :: b :: flattenWire rest

def readProgress {m k : ℕ} (label : Bits (k+m)) : Progress m k → Observation (Bits k)
  | .send word => .send word
  | .complete _ => .done (privateIndex (m := m) label)
  | .abort => .abort

private theorem row_length {n pos : ℕ} {word : Message} {row : Bits n}
    (h : decodeRow n pos word = some row) : word.length = pos + n + 1 := by
  unfold decodeRow at h
  split at h
  next leading =>
    have size := congrArg List.length leading
    simp only [List.length_take, List.length_replicate] at size
    cases drop : word.drop pos with
    | nil => simp [drop] at h
    | cons b rest =>
      cases b
      · simp [drop] at h
      · simp only [drop] at h
        have len : rest.length = n := by
          by_contra ne
          simp [decodeBits, ne] at h
        have suffix := congrArg List.length drop
        simp only [List.length_drop, List.length_cons] at suffix
        omega
  next => contradiction

omit [Fintype X] in
/-- On each tape and every complete exchange prefix, the finite protocol
emits the native word, returns the native private index, or aborts. -/
theorem observe_protocol (room : 1 ≤ bound) (k m position : ℕ) (fits : position+k+m ≤ bound)
    (label : X → Bits (k+m)) (x : X) (wire : Transcript) :
    observe x (protocol (bound := bound) k m position label) (flattenWire wire) =
      readProgress (label x) (process m k position (label x) wire) := by
  induction m generalizing position wire with
  | zero => cases wire with | nil => rfl | cons pair tail => cases pair; rfl
  | succ m ih =>
    rcases wire with _ | ⟨⟨prompt,reply⟩, wire⟩
    · simp [observe, protocol, flattenWire, process, readProgress]
    cases prompt with
    | cons b bs => simp [observe, protocol, flattenWire, process, readProgress]
    | nil =>
      by_cases wide : reply.length ≤ bound
      · have encoded := WireWord.wire_encode reply wide
        cases decoded : decodeRow (k+m) position reply with
        | none => simp [observe, protocol, flattenWire, afterRow, wide, encoded, decoded, process, readProgress]
        | some row =>
          let answer := innerProduct (cons true row) (label x)
          rcases wire with _ | ⟨⟨sent,ack⟩, wire⟩
          · simp [observe, protocol, flattenWire, afterRow, wide, encoded, decoded,
              respond, wire_bit room, process, readProgress]
          by_cases sentEq : sent = [answer]
          · subst sent
            cases ack with
            | nil =>
              have next := ih (position+1) (by omega) (fun y => Fin.tail (label y)) wire
              have ackWire : WireWord.wire (WireWord.encode bound []) = [] := wire_blank bound
              simp [flattenWire, protocol, observe, wide, afterRow, encoded, decoded,
                respond, wire_bit room, answer, afterAnswer, ackWire, next, process]
              cases process m k (position+1) (Fin.tail (label x)) wire <;> rfl
            | cons b bs =>
              by_cases ackFits : (b::bs).length ≤ bound
              · have ackWire := WireWord.wire_encode (b::bs) ackFits
                have ackShort : bs.length < bound := by simpa using ackFits
                simp [observe, protocol, flattenWire, afterRow, wide, encoded, decoded,
                  respond, wire_bit room, answer, afterAnswer, ackShort, ackWire, process, readProgress]
              · have ackLong : ¬bs.length < bound := by simpa using ackFits
                simp [observe, protocol, flattenWire, afterRow, wide, encoded, decoded,
                  respond, wire_bit room, answer, ackLong, process, readProgress]
          · have sentNe : sent ≠ [innerProduct (cons true row) (label x)] := sentEq
            have wrong : process (m+1) k position (label x) (([],reply)::(sent,ack)::wire) = .abort := by
              cases sent with
              | nil => simp [process, decoded]
              | cons b bs =>
                cases bs with
                | nil =>
                  have ne : b ≠ innerProduct (cons true row) (label x) := by simpa using sentNe
                  cases ack with
                  | nil => simp [process, decoded, ne]
                  | cons _ _ => simp [process, decoded]
                | cons b' rest => cases ack <;> simp [process, decoded]
            simp [observe, protocol, flattenWire, afterRow, wide, encoded, decoded,
              respond, wire_bit room, sentNe, wrong, readProgress]
      · have absent : decodeRow (k+m) position reply = none := by
          cases h : decodeRow (k+m) position reply with
          | none => rfl
          | some row => have length := row_length h; omega
        simp [observe, protocol, flattenWire, wide, process, absent, readProgress]

omit [Fintype X] in
theorem observe_nativeOn (N : NodeSpec) (fits : 7*N.inputWidth ≤ bound) (read : X → Tape N)
    (x : X) (wire : Transcript) :
    observe x (nativeOn (bound := bound) N read) (flattenWire wire) =
      readProgress (N.label (read x).1 (read x).2) (N.localRun (read x).1 (read x).2 wire) := by
  apply observe_protocol ((native_room N).trans fits)
  have := N.outputFit
  unfold NodeSpec.challenges
  omega

theorem observe_native (N : NodeSpec) (x : Tape N) (wire : Transcript) :
    observe x (native N) (flattenWire wire) = readProgress (N.label x.1 x.2) (N.localRun x.1 x.2 wire) := by
  exact observe_nativeOn N le_rfl id x wire

end

end OwfCommit.NodeProtocol
