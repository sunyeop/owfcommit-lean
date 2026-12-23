import V19ParentHiding
import V19NodeProtocol

/-! Standalone composition of scheduled child exchanges with a native parent. -/
namespace OwfCommit.V19SubtreeStep

open InteractiveHashing InterleavedHiding NativeHonestTree NativeSubtreeHiding SeededTreeHiding
open scoped BigOperators Classical
noncomputable section

variable {I X Y : Type} [DecidableEq I] [Fintype I] [Fintype X] {k bound : ℕ}

abbrev Tape (I X : Type) (N : NodeSpec) := (I → X) × Bits N.seedWidth

/-- Retain the schedule's actual child exchanges and substitute the native
parent at each completed child path. -/
def compose (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth) :
    {s : I → Protocol X (Bits k) (WireWord bound)} → Scheduled s →
      Protocol (Tape I X N) (Bits N.outputWidth) (WireWord bound)
  | _, .abort _ => .abort
  | _, .done out => V19NodeProtocol.nativeOn N
    (fun x => (pack (fun i => out i (x.1 i)), x.2))
  | _, .exchange _ i msg _ _ next =>
    .send (fun x => msg (x.1 i)) (fun a => .receive (fun b => compose N pack (next a b)))

variable {Θ : Type} [Fintype Θ]

/-- Mix the child product priors with their original weights, then append
the independent fresh seed for this parent. -/
def tapePrior (N : NodeSpec) (w : Θ → ℝ) (p : Θ → I → X → ℝ) (x : Tape I X N) : ℝ :=
  (∑ b, w b * ∏ i, p b i (x.1 i)) / Fintype.card (Bits N.seedWidth)

omit [Fintype X] in
private theorem prod_restrict (p : I → X → ℝ) (i : I) (msg : X → WireWord bound)
    (a : WireWord bound) (x : I → X) :
    (∏ j, (Function.update p i (restrict msg a (p i))) j (x j)) =
      if msg (x i) = a then ∏ j, p j (x j) else 0 := by
  by_cases h : msg (x i) = a
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro j _
    by_cases same : j = i
    · subst j; simp [restrict, h]
    · simp [Function.update_of_ne same]
  · rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [restrict, h])

omit [Fintype X] in
private theorem restrict_tape (N : NodeSpec) (w : Θ → ℝ) (p : Θ → I → X → ℝ)
    (i : I) (msg : X → WireWord bound) (a : WireWord bound) :
    restrict (fun x : Tape I X N => msg (x.1 i)) a (tapePrior N w p) =
      tapePrior N w (fun b => Function.update (p b) i (restrict msg a (p b i))) := by
  funext x
  simp only [restrict, tapePrior, prod_restrict]
  split_ifs <;> simp

def childWeight (w : Θ → ℝ) (p : Θ → I → X → ℝ)
    {s : I → Protocol X (Bits k) (WireWord bound)} (C : Run s) (v : C.Path) (z : I → Bits k) : ℝ :=
  ∑ b, w b * C.joint (p b) v z

def parentScore (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    (w : Θ → ℝ) (p : Θ → I → X → ℝ) {s : I → Protocol X (Bits k) (WireWord bound)}
    (C : Run s) (R : C.Path → Root.Receiver N.challenges N.outputWidth) : ℝ :=
  ∑ v : C.Path, Root.collision (R v) (NativeNodeHiding.labelPrior N (childWeight w p C v ∘ pack.symm))

private theorem labelPrior_zero (N : NodeSpec) :
    NativeNodeHiding.labelPrior N (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [NativeNodeHiding.labelPrior, SeededTreeHiding.label, push]

private theorem parentScore_abort (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    (w : Θ → ℝ) (p : Θ → I → X → ℝ) (s : I → Protocol X (Bits k) (WireWord bound))
    (R : (Run.abort s).Path → Root.Receiver N.challenges N.outputWidth) :
    parentScore N pack w p (.abort s) R = 0 := by
  simp [parentScore, childWeight, Run.joint, Function.comp_def, labelPrior_zero, Root.collision, sqrtCollision]

set_option allowUnsafeReducibility true in
attribute [local reducible] Root.Receiver

private def neutral (k : ℕ) : (m : ℕ) → Root.Receiver m k
  | 0 => 0
  | m+1 => (fun _ => 0, fun _ _ => neutral k m)

private theorem neutral_valid (k m : ℕ) : Root.valid (neutral k m) := by
  induction m with
  | zero => change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; norm_num
  | succ m ih =>
    change (∀ _ : Bits (k+m), (0 : ℝ) ≤ 0) ∧ (∑ _ : Bits (k+m), (0 : ℝ)) ≤ 1 ∧
      ∀ (_ : Bits (k+m)) (_ : Bool), Root.valid (neutral k m)
    simp [ih]

private theorem push_comp {S T U : Type} [Fintype S] [Fintype T]
    (f : T → U) (read : S → T) (law : S → ℝ) :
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

private theorem packed_output [DecidableEq Y] {p : I → X → ℝ} (pack : (I → Bits k) ≃ Y)
    (out : I → X → Bits k) (z : Y) :
    (∑ x : I → X, if pack (fun i => out i (x i)) = z then ∏ i, p i (x i) else 0) =
      ∏ i, push (out i) (p i) (pack.symm z i) := by
  simp only [push]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : pack (fun i => out i (x i)) = z
  · rw [ite_eq_left h]
    have eq i : out i (x i) = pack.symm z i := congrFun (pack.eq_symm_apply.mpr h) i
    simp only [eq, ite_true]
  · rw [ite_eq_right h]
    have diff : (fun i => out i (x i)) ≠ pack.symm z := fun eq => h (pack.eq_symm_apply.mp eq)
    obtain ⟨i,ne⟩ := Function.ne_iff.mp diff
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ne)).symm

private theorem product_finish (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    (w : Θ → ℝ) (p : Θ → I → X → ℝ) (out : I → X → Bits k) :
    push (fun x : Tape I X N => N.label (pack (fun i => out i (x.1 i))) x.2) (tapePrior N w p) =
      NativeNodeHiding.labelPrior N (fun a => ∑ b, w b * ∏ i, push (out i) (p b i) (pack.symm a i)) := by
  let read (x : Tape I X N) : V19NodeProtocol.Tape N := (pack (fun i => out i (x.1 i)), x.2)
  change push ((fun x : V19NodeProtocol.Tape N => N.label x.1 x.2) ∘ read) (tapePrior N w p) = _
  rw [push_comp]
  have localLaw : push read (tapePrior N w p) =
      V19NodeProtocol.prior N (fun a => ∑ b, w b * ∏ i, push (out i) (p b i) (pack.symm a i)) := by
    funext a
    obtain ⟨z,g⟩ := a
    unfold push tapePrior V19NodeProtocol.prior
    rw [Fintype.sum_prod_type]
    have chooseSeed (x : I → X) :
        (∑ h : Bits N.seedWidth, if read (x,h) = (z,g) then
          (∑ b, w b * ∏ i, p b i (x i)) / Fintype.card (Bits N.seedWidth) else 0) =
          if pack (fun i => out i (x i)) = z then
            (∑ b, w b * ∏ i, p b i (x i)) / Fintype.card (Bits N.seedWidth) else 0 := by
      rw [Finset.sum_eq_single g]
      · simp [read]
      · intro h _ ne; simp [read, ne]
      · simp
    have separate (x : I → X) :
        (if pack (fun i => out i (x i)) = z then
          (∑ b, w b * ∏ i, p b i (x i)) / Fintype.card (Bits N.seedWidth) else 0) =
          ∑ b, w b * (if pack (fun i => out i (x i)) = z then ∏ i, p b i (x i) else 0) /
            Fintype.card (Bits N.seedWidth) := by
      by_cases h : pack (fun i => out i (x i)) = z <;> simp [h, Finset.sum_div]
    simp only [chooseSeed, separate]
    rw [Finset.sum_comm]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have packed := packed_output (p := p b) pack out z
    congr 2
  unfold V19NodeProtocol.prior at localLaw
  rw [localLaw]
  exact (funext (NativeNodeHiding.labelPrior_actual N
    (fun a => ∑ b, w b * ∏ i, push (out i) (p b i) (pack.symm a i)))).symm

private theorem parentScore_send (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    (w : Θ → ℝ) (p : Θ → I → X → ℝ) {s : I → Protocol X (Bits k) (WireWord bound)}
    (i : I) (msg : X → WireWord bound) (localNext : WireWord bound → Protocol X (Bits k) (WireWord bound))
    (legal : s i = .send msg localNext) (C : ∀ a, Run (Function.update s i (localNext a)))
    (R : ∀ a, (C a).Path → Root.Receiver N.challenges N.outputWidth) :
    parentScore N pack w p (.send s i msg localNext legal C) (fun v => R v.1 v.2) =
      ∑ a, parentScore N pack w (fun b => Function.update (p b) i (restrict msg a (p b i))) (C a) (R a) := by
  unfold parentScore
  change (∑ v : Σ a, (C a).Path, _) = _
  rw [Fintype.sum_sigma]
  rfl

structure Realization (N : NodeSpec) (s : I → Protocol X (Bits k) (WireWord bound)) where
  run : Run s
  valid : run.valid
  receiver : run.Path → Root.Receiver N.challenges N.outputWidth
  receiverValid : ∀ v, Root.valid (receiver v)

private def abortRealization (N : NodeSpec) (s : I → Protocol X (Bits k) (WireWord bound)) :
    Realization N s := ⟨.abort s, trivial, fun _ => neutral N.outputWidth N.challenges, fun _ => neutral_valid _ _⟩

private def chosenBranch {N : NodeSpec} (s : WireWord bound → I → Protocol X (Bits k) (WireWord bound))
    (b : WireWord bound) (C : Realization N (s b)) (c : WireWord bound) : Realization N (s c) :=
  if h : c = b then h.symm ▸ C else abortRealization N (s c)

private def Realization.cast {N : NodeSpec} {s t : I → Protocol X (Bits k) (WireWord bound)}
    (h : s = t) (x : Realization N s) : Realization N t := h ▸ x

@[simp] private theorem Realization.score_cast {N : NodeSpec}
    {s t : I → Protocol X (Bits k) (WireWord bound)} (h : s = t) (x : Realization N s)
    (pack : (I → Bits k) ≃ Bits N.inputWidth) (w : Θ → ℝ) (p : Θ → I → X → ℝ) :
    parentScore N pack w p (x.cast h).run (x.cast h).receiver = parentScore N pack w p x.run x.receiver := by
  cases h
  rfl

private def chooseReply (b : WireWord bound) (c : WireWord bound) : ℝ := if c = b then 1 else 0

private theorem chooseReply_nonneg (b c : WireWord bound) : 0 ≤ chooseReply b c := by
  unfold chooseReply
  split <;> norm_num

private def receiveRealization (N : NodeSpec) {s : I → Protocol X (Bits k) (WireWord bound)}
    (i : I) (next : WireWord bound → Protocol X (Bits k) (WireWord bound)) (legal : s i = .receive next)
    (b : WireWord bound) (C : Realization N (Function.update s i (next b))) : Realization N s :=
  let branch := chosenBranch (fun c => Function.update s i (next c)) b C
  { run := .receive s i next legal (chooseReply b) (chooseReply_nonneg b) (fun c => (branch c).run)
    valid := ⟨by simp [chooseReply], fun c => (branch c).valid⟩
    receiver := fun v => (branch v.1).receiver v.2
    receiverValid := fun v => (branch v.1).receiverValid v.2 }

set_option maxHeartbeats 800000 in
private theorem parentScore_receive (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    (w : Θ → ℝ) (p : Θ → I → X → ℝ) {s : I → Protocol X (Bits k) (WireWord bound)}
    (i : I) (next : WireWord bound → Protocol X (Bits k) (WireWord bound)) (legal : s i = .receive next)
    (b : WireWord bound) (C : Realization N (Function.update s i (next b))) :
    parentScore N pack w p (receiveRealization N i next legal b C).run
      (receiveRealization N i next legal b C).receiver = parentScore N pack w p C.run C.receiver := by
  let branch := chosenBranch (fun c => Function.update s i (next c)) b C
  change (∑ v : Σ c, (branch c).run.Path, Root.collision ((branch v.1).receiver v.2)
    (NativeNodeHiding.labelPrior N (fun z => ∑ a, w a *
      (chooseReply b v.1 * (branch v.1).run.joint (p a) v.2 (pack.symm z))))) = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  · have same : branch b = C := by
      unfold branch chosenBranch
      split
      · rfl
      · contradiction
    simp only [chooseReply]
    generalize branch b = B at same ⊢
    subst B
    simp only [ite_true, one_mul, parentScore, childWeight, Function.comp_def]
  · intro c _ ne
    simp [chooseReply, ne, labelPrior_zero, Root.collision, sqrtCollision]
  · simp

private theorem attains_send {S T M : Type} [Fintype S] [Fintype T] [Fintype M] [Nonempty M]
    {msg : S → M} {next : M → Protocol S T M} {p : S → ℝ} {g : ℝ}
    (h : (Protocol.send msg next).Attains p g) :
    ∃ score : M → ℝ, g = ∑ a, score a ∧ ∀ a, (next a).Attains (restrict msg a p) (score a) := by
  cases h with | send _ _ _ score h => exact ⟨score,rfl,h⟩

private theorem attains_receive {S T M : Type} [Fintype S] [Fintype T] [Fintype M] [Nonempty M]
    {next : M → Protocol S T M} {p : S → ℝ} {g : ℝ}
    (h : (Protocol.receive next).Attains p g) : ∃ a, (next a).Attains p g := by
  cases h with | receive _ _ a _ h => exact ⟨a,h⟩

/-- A deterministic receiver for the composed subtree induces a valid
interleaved child run and a valid parent continuation on each completed path. -/
theorem attain_realized (room : 1 ≤ bound) (N : NodeSpec) (pack : (I → Bits k) ≃ Bits N.inputWidth)
    {s : I → Protocol X (Bits k) (WireWord bound)} (P : Scheduled s)
    (w : Θ → ℝ) (p : Θ → I → X → ℝ) (g : ℝ) (h : (compose N pack P).Attains (tapePrior N w p) g) :
    ∃ C : Realization N s, parentScore N pack w p C.run C.receiver = g := by
  induction P generalizing p g with
  | abort s =>
    change (Protocol.abort : Protocol (Tape I X N) (Bits N.outputWidth) (WireWord bound)).Attains _ _ at h
    cases h
    refine ⟨abortRealization N s, ?_⟩
    exact parentScore_abort N pack w p s _
  | done out =>
    let read (x : Tape I X N) := N.label (pack (fun i => out i (x.1 i))) x.2
    obtain ⟨r,valid,score⟩ := V19NodeProtocol.attains_receiver room N.outputWidth N.challenges 0 read _ g h
    refine ⟨⟨.done out, trivial, fun _ => r, fun _ => valid⟩, ?_⟩
    rw [← score, product_finish]
    change (∑ _ : Unit, _) = _
    rw [Fintype.sum_unique]
    rfl
  | exchange s i msg nextLocal legal branches ih =>
    change (Protocol.send _ _).Attains (tapePrior N w p) g at h
    obtain ⟨scores,rfl,attains⟩ := attains_send h
    let mid : WireWord bound → I → Protocol X (Bits k) (WireWord bound) :=
      fun a => Function.update s i (.receive (nextLocal a))
    let q (a : WireWord bound) := fun b => Function.update (p b) i (restrict msg a (p b i))
    have oneBranch (a : WireWord bound) : ∃ C : Realization N (mid a),
        parentScore N pack w (q a) C.run C.receiver = scores a := by
      obtain ⟨b,scoreH⟩ := attains_receive (attains a)
      rw [restrict_tape] at scoreH
      obtain ⟨C,score⟩ := ih a b (q a) (scores a) scoreH
      have receiveLegal : mid a i = .receive (nextLocal a) := Function.update_self i _ _
      have updateMid : Function.update (mid a) i (nextLocal a b) =
          Function.update s i (nextLocal a b) := Function.update_idem _ _ _
      refine ⟨receiveRealization N i (nextLocal a) receiveLegal b (C.cast updateMid.symm), ?_⟩
      rw [parentScore_receive, Realization.score_cast, score]
    choose C score using oneBranch
    refine ⟨⟨.send s i msg (fun a => .receive (nextLocal a)) legal (fun a => (C a).run),
      fun a => (C a).valid, fun v => (C v.1).receiver v.2, fun v => (C v.1).receiverValid v.2⟩, ?_⟩
    exact (parentScore_send N pack w p i msg (fun a => .receive (nextLocal a)) legal
      (fun a => (C a).run) (fun a => (C a).receiver)).trans (Finset.sum_congr rfl fun a _ => score a)

private theorem labelPrior_mix (N : NodeSpec) (w : Θ → ℝ) (p : Θ → Bits N.inputWidth → ℝ)
    (z : Bits (N.outputWidth + N.challenges)) :
    NativeNodeHiding.labelPrior N (fun x => ∑ b, w b * p b x) z =
      ∑ b, w b * NativeNodeHiding.labelPrior N (p b) z := by
  unfold NativeNodeHiding.labelPrior SeededTreeHiding.label push
  simp only [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum, mul_ite, mul_zero, Finset.ite_sum_zero]
  rw [Finset.sum_comm]

section V19

open NativeNodeHiding V19ParentHiding V19Parameters
open NativeRootHiding (successes)

variable {n level : ℕ} (j : Fin 7) (second : Bool)

local notation "N" => internal n level j second

/-- The parent tape law conditions the product child tapes on the actual
parent membership event and keeps its own seed independent. -/
def eventTape (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool) (x : Tape (Fin 7) X N) : ℝ :=
  (if threshold j second ≤ successes (fun i => m i (x.1 i)) then ∏ i, p i (x.1 i) else 0) /
    eventMass p m (threshold j second) / Fintype.card (Bits (N).seedWidth)

theorem eventTape_eq (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) (m : Fin 7 → X → Bool) :
    eventTape (n := n) (level := level) j second p m =
      tapePrior N (eventWeight p m (threshold j second)) (fun b i => childPrior p m i (b i)) := by
  funext x
  unfold eventTape tapePrior
  rw [eventPrior_eq p hp m]

private theorem parentScore_eq (p : Fin 7 → X → ℝ) (m : Fin 7 → X → Bool)
    {s : Fin 7 → Protocol X (Bits (output n level)) (WireWord bound)} (C : Run s)
    (R : C.Path → Root.Receiver (N).challenges (N).outputWidth) :
    parentScore N NativeTargetHash.pack (eventWeight p m (threshold j second))
        (fun b i => childPrior p m i (b i)) C R =
      ∑ v : C.Path × PublicTranscript (N).challenges (N).outputWidth,
        sqrtCollision (fun d => parentLaw j second C R p m (v,d)) := by
  unfold parentScore Root.collision
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  funext d
  simp only [parentLaw, patternLaw, Root.output, childWeight, Function.comp_def, labelPrior_mix,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- The standalone `Attains` form of the v19 parent weak bound. Each child
law entering the native parent is the original-weight joint output law of
the recovered interleaving, including abort mass as zero. -/
theorem attains_parent (room : 1 ≤ bound)
    {s : Fin 7 → Protocol X (Bits (output n level)) (WireWord bound)} (P : Scheduled s)
    (p : Fin 7 → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) (m : Fin 7 → X → Bool)
    (selected : ∀ i g, (s i).Attains (childPrior p m i true) g → g ≤ weakRate (output n level))
    (g : ℝ) (h : (compose N NativeTargetHash.pack P).Attains (eventTape j second p m) g) :
    g ≤ weakRate (N).outputWidth := by
  rw [eventTape_eq j second p hp m] at h
  obtain ⟨C,score⟩ := attain_realized room N NativeTargetHash.pack P _ _ _ h
  rw [← score, parentScore_eq j second p m]
  exact parent_bound j second C.run C.valid C.receiver C.receiverValid p hp m selected

theorem eventTape_level {a : Overlap.Level} (read : Fin 7 → X → a.Carrier)
    (p : Fin 7 → X → ℝ) (x : Tape (Fin 7) X N) :
    eventTape j second p (fun i y => mark a second (read i y)) x =
      NativeNodeHiding.normalize (fun y : Fin 7 → X => if mark (a.parent j) second (fun i => read i (y i)) then
        ∏ i, p i (y i) else 0) x.1 / Fintype.card (Bits (N).seedWidth) := by
  unfold eventTape NativeNodeHiding.normalize
  rw [eventMass_eq]
  simp only [parent_membership]

end V19

end
end OwfCommit.V19SubtreeStep
