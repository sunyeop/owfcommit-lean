import OwfCommit.Binding.MembershipTape
import OwfCommit.Opening.OpenedPosterior

/-! Disintegrate the actual native sender sampler into first disclosures and
the independent residual preimage and second-seed tapes. -/
namespace OwfCommit.NativeDisclosures

open NativeHonestTree NativeNodeHiding ThresholdParameters
open scoped Classical ENNReal

noncomputable section

variable {n d : ℕ}

/-- The disclosed image has the original image distribution of a uniform source. -/
def imageLaw (f : Bits n → Bits d) : PMF (Bits d) := (PMF.uniformOfFintype (Bits n)).map f

/-- The posterior is uniform on the original fiber. The choice on an empty
fiber is used only at images of probability zero. -/
def sourcePosterior (f : Bits n → Bits d) (y : Bits d) : PMF (Bits n) :=
  if h : (sourceFiber f y).Nonempty then PMF.uniformOfFinset (sourceFiber f y) h
  else PMF.uniformOfFintype (Bits n)

theorem imageLaw_apply (f : Bits n → Bits d) (y : Bits d) :
    imageLaw f y = ((sourceFiber f y).card : ℝ≥0∞) * (Fintype.card (Bits n) : ℝ≥0∞)⁻¹ := by
  simp only [imageLaw, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _x ∈ sourceFiber f y, (Fintype.card (Bits n) : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp [sourceFiber, coverSet, eq_comm]
    _ = _ := by simp [nsmul_eq_mul]

theorem imageLaw_support (f : Bits n → Bits d) (y : Bits d) :
    y ∈ (imageLaw f).support ↔ (sourceFiber f y).Nonempty := by
  rw [PMF.mem_support_iff, imageLaw_apply, mul_ne_zero_iff]
  simpa using (Finset.nonempty_iff_ne_empty (s := sourceFiber f y)).symm

theorem sourcePosterior_support (f : Bits n → Bits d) (y : Bits d)
    (support : y ∈ (imageLaw f).support) (x : Bits n) :
    x ∈ (sourcePosterior f y).support ↔ f x = y := by
  have h := (imageLaw_support f y).1 support
  rw [sourcePosterior, dite_eq_left h, PMF.mem_support_iff, PMF.uniformOfFinset_apply]
  simp [sourceFiber, coverSet]

theorem sourcePosterior_real (f : Bits n → Bits d) (y : Bits d)
    (support : y ∈ (imageLaw f).support) (x : Bits n) :
    (sourcePosterior f y x).toReal = uniformOn (sourceFiber f y) x := by
  rw [sourcePosterior, dite_eq_left ((imageLaw_support f y).1 support), PMF.uniformOfFinset_apply, uniformOn]
  split_ifs <;> simp [ENNReal.toReal_inv]

private theorem image_mul_sourcePosterior (f : Bits n → Bits d) (y : Bits d) (x : Bits n) :
    imageLaw f y * sourcePosterior f y x =
      if f x = y then PMF.uniformOfFintype (Bits n) x else 0 := by
  by_cases same : f x = y
  · have member : x ∈ sourceFiber f y := (mem_coverSet x).2 same
    have fiber : (sourceFiber f y).Nonempty := ⟨x,member⟩
    let count : ℝ≥0∞ := (sourceFiber f y).card
    let weight : ℝ≥0∞ := (Fintype.card (Bits n) : ℝ≥0∞)⁻¹
    have positive : count ≠ 0 := by simpa [count] using Finset.card_ne_zero.mpr fiber
    have finite : count ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [imageLaw_apply, sourcePosterior, dite_eq_left fiber, PMF.uniformOfFinset_apply_of_mem _ member,
      ite_eq_left same, PMF.uniformOfFintype_apply]
    change (count * weight) * count⁻¹ = weight
    rw [mul_right_comm, ENNReal.mul_inv_cancel positive finite, one_mul]
  · by_cases fiber : (sourceFiber f y).Nonempty
    · have off : x ∉ sourceFiber f y := fun h => same ((mem_coverSet x).1 h)
      rw [sourcePosterior, dite_eq_left fiber, PMF.uniformOfFinset_apply_of_notMem _ off,
        ite_eq_right same, mul_zero]
    · have empty : (sourceFiber f y).card = 0 := by
        by_contra ne
        exact fiber (Finset.card_ne_zero.mp ne)
      simp [imageLaw_apply, empty, same]

private theorem fixed_pair {X Y : Type} [Fintype Y] (y : X) (p : PMF Y) (u : X) (v : Y) :
    p.map (y,·) (u,v) = if u = y then p v else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  by_cases same : u = y <;> simp [same, Prod.mk.injEq]

/-- Exact joint law on the image and the original source before any wire interaction. -/
theorem source_disclosure (f : Bits n → Bits d) :
    (PMF.uniformOfFintype (Bits n)).map (fun x => (f x,x)) =
      (imageLaw f).bind (fun y => (sourcePosterior f y).map (y,·)) := by
  ext z
  obtain ⟨y,x⟩ := z
  rw [PMF.bind_apply, tsum_fintype]
  simp only [fixed_pair, mul_ite, mul_zero]
  rw [Finset.sum_eq_single y]
  · rw [ite_eq_left rfl, image_mul_sourcePosterior, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single x]
    · simp [Prod.mk.injEq, eq_comm]
    · intro u _ different
      simp [Prod.mk.injEq, Ne.symm different]
    · simp
  · intro v _ different
    simp [Ne.symm different]
  · simp

theorem source_resample (f : Bits n → Bits d) :
    (imageLaw f).bind (sourcePosterior f) = PMF.uniformOfFintype (Bits n) := by
  have h := congrArg (fun p : PMF (Bits d × Bits n) => p.map Prod.snd) (source_disclosure f)
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def,
    show (fun x : Bits n => x) = id from rfl, PMF.map_id] using h.symm

/-- Sample an independent finite family, with each member's type determined
by its public child shape. -/
def samplePi : (m : ℕ) → {X : Fin m → Type} → (∀ i, PMF (X i)) → PMF ((i : Fin m) → X i)
  | 0, _, _ => PMF.pure (fun i => Fin.elim0 i)
  | m+1, _, p => (p 0).bind fun a => (samplePi m (fun i => p i.succ)).map (Fin.cons a)

theorem samplePi_map {m : ℕ} {X Y : Fin m → Type} (p : ∀ i, PMF (X i)) (g : ∀ i, X i → Y i) :
    (samplePi m p).map (fun x i => g i (x i)) = samplePi m (fun i => (p i).map (g i)) := by
  induction m with
  | zero =>
    simp only [samplePi, PMF.pure_map]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ m ih =>
    simp only [samplePi, PMF.map_bind, PMF.bind_map, ← ih, PMF.map_comp]
    congr 1
    funext a
    congr 1
    funext t
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem samplePi_const {Y : Type} (m : ℕ) (p : Fin m → PMF Y) :
    samplePi m p = sampleTuple m p := by
  induction m with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ m ih => simp only [samplePi, sampleTuple, ih]

/-- Disintegrating independent coordinates keeps their residual samplers
independent conditional on the full disclosed vector. -/
theorem samplePi_bind {m : ℕ} {X Y : Fin m → Type} (p : ∀ i, PMF (X i)) (q : ∀ i, X i → PMF (Y i)) :
    samplePi m (fun i => (p i).bind (q i)) =
      (samplePi m p).bind (fun x => samplePi m (fun i => q i (x i))) := by
  induction m with
  | zero => simp [samplePi]
  | succ m ih =>
    simp only [samplePi, ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map]
    apply congrArg
    funext x
    exact PMF.bind_comm _ _ _

private theorem pair_support {X Y : Type} (p : PMF X) (q : X → PMF Y) (x : X) (y : Y) :
    (x,y) ∈ (p.bind fun a => (q a).map (a,·)).support ↔ x ∈ p.support ∧ y ∈ (q x).support := by
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,rfl,rfl⟩
    exact ⟨ha,hb⟩
  · rintro ⟨hx,hy⟩
    exact ⟨x,hx,y,hy,rfl,rfl⟩

theorem samplePi_support {m : ℕ} {X : Fin m → Type} (p : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    x ∈ (samplePi m p).support ↔ ∀ i, x i ∈ (p i).support := by
  induction m with
  | zero =>
    simp [samplePi, Subsingleton.elim x (fun i => Fin.elim0 (α := X i) i)]
  | succ m ih =>
    simp only [samplePi, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, ih]
    constructor
    · rintro ⟨head,h,tail,t,rfl⟩
      intro i
      exact Fin.cases h t i
    · intro h
      exact ⟨x 0,h 0,(fun i => x i.succ),(fun i => h i.succ),Fin.cons_self_tail x⟩

private theorem map_injective_apply {X Y : Type} (p : PMF X) (f : X → Y)
    (inj : Function.Injective f) (x : X) : (p.map f) (f x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro a ne
    exact ite_eq_right (fun same => ne (inj same).symm)

/-- Pointwise mass of the independent sampled coordinates. -/
theorem samplePi_apply {m : ℕ} {X : Fin m → Type} (p : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    (samplePi m p) x = ∏ i, p i (x i) := by
  induction m with
  | zero =>
    have same : x = fun i => Fin.elim0 i := Subsingleton.elim _ _
    simp [samplePi, same]
  | succ m ih =>
    simp only [samplePi, PMF.bind_apply]
    rw [tsum_eq_single (x 0)]
    · let tail := samplePi m (fun i => p i.succ)
      have inj : Function.Injective (Fin.cons (x 0) : ((i : Fin m) → X i.succ) → (i : Fin (m+1)) → X i) := by
        intro a b eq
        funext i
        exact congrFun eq i.succ
      have rt : (tail.map (Fin.cons (x 0))) x = tail (fun i => x i.succ) :=
        (Fin.cons_self_tail x) ▸ map_injective_apply tail _ inj (fun i => x i.succ)
      rw [rt, Fin.prod_univ_succ]
      exact congrArg (p 0 (x 0) * ·) (ih _ _)
    · intro y different
      have off : x ∉ ((samplePi m fun i => p i.succ).map (Fin.cons y)).support := by
        intro h
        obtain ⟨z,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        exact different (congrFun eq 0)
      rw [PMF.mem_support_iff, not_ne_iff] at off
      rw [off, mul_zero]

private theorem pair_apply {X Y : Type} (p : PMF X) (q : X → PMF Y) (x : X) (y : Y) :
    (p.bind fun a => (q a).map (a,·)) (x,y) = p x * q x y := by
  rw [PMF.bind_apply, tsum_eq_single x]
  · exact congrArg (p x * ·) (map_injective_apply (q x) (x,·) (fun _ _ h => congrArg Prod.snd h) y)
  · intro a ne
    have off : (x,y) ∉ ((q a).map (a,·)).support := by
      intro h
      obtain ⟨u,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact ne (congrArg Prod.fst eq)
    rw [PMF.mem_support_iff, not_ne_iff] at off
    rw [off, mul_zero]

/-- Every leaf retains its unpadded disclosed image. Every node retains
its original first seed. The public shape fixes all IDs and widths. -/
def Disclosure (d : ℕ) : Shape → Type
  | .source _ first _ => Bits d × Bits first.seedWidth
  | .parent _ first _ ar ch => ((i : Fin ar) → Disclosure d (ch i)) × Bits first.seedWidth

/-- The residual source tape and the independent second seed of every node. -/
def Residual (n : ℕ) : Shape → Type
  | .source _ _ second => Bits n × Bits second.seedWidth
  | .parent _ _ second ar ch => ((i : Fin ar) → Residual n (ch i)) × Bits second.seedWidth

set_option allowUnsafeReducibility true in
attribute [local reducible] Disclosure Residual

@[instance_reducible] def disclosureFinite (d : ℕ) : (s : Shape) → Fintype (Disclosure d s)
  | .source _ first _ => inferInstanceAs (Fintype (Bits d × Bits first.seedWidth))
  | .parent _ first _ ar ch =>
    letI : ∀ i, Fintype (Disclosure d (ch i)) := fun i => disclosureFinite d (ch i)
    inferInstanceAs (Fintype (((i : Fin ar) → Disclosure d (ch i)) × Bits first.seedWidth))

@[instance_reducible] def residualFinite (n : ℕ) : (s : Shape) → Fintype (Residual n s)
  | .source _ _ second => inferInstanceAs (Fintype (Bits n × Bits second.seedWidth))
  | .parent _ _ second ar ch =>
    letI : ∀ i, Fintype (Residual n (ch i)) := fun i => residualFinite n (ch i)
    inferInstanceAs (Fintype (((i : Fin ar) → Residual n (ch i)) × Bits second.seedWidth))

instance (d : ℕ) (s : Shape) : Fintype (Disclosure d s) := disclosureFinite d s
instance (n : ℕ) (s : Shape) : Fintype (Residual n s) := residualFinite n s

def publicLaw (f : Bits n → Bits d) : (s : Shape) → PMF (Disclosure d s)
  | .source _ first _ => (imageLaw f).bind fun y =>
      (PMF.uniformOfFintype (Bits first.seedWidth)).map (y,·)
  | .parent _ first _ ar ch => (samplePi ar (fun i => publicLaw f (ch i))).bind fun x =>
      (PMF.uniformOfFintype (Bits first.seedWidth)).map (x,·)

def residualLaw (f : Bits n → Bits d) : (s : Shape) → Disclosure d s → PMF (Residual n s)
  | .source _ _ second, y => (sourcePosterior f y.1).bind fun x =>
      (PMF.uniformOfFintype (Bits second.seedWidth)).map (x,·)
  | .parent _ _ second ar ch, y => (samplePi ar (fun i => residualLaw f (ch i) (y.1 i))).bind fun x =>
      (PMF.uniformOfFintype (Bits second.seedWidth)).map (x,·)

theorem residual_source (f : Bits n → Bits d) (id : ℕ) (first second : NodeSpec)
    (p : Disclosure d (.source id first second)) (r : Residual n (.source id first second)) :
    residualLaw f (.source id first second) p r = sourcePosterior f p.1 r.1 *
      (Fintype.card (Bits second.seedWidth) : ℝ≥0∞)⁻¹ := by
  obtain ⟨x,g⟩ := r
  rw [residualLaw, pair_apply, PMF.uniformOfFintype_apply]

theorem residual_parent (f : Bits n → Bits d) (id : ℕ) (first second : NodeSpec)
    (ar : ℕ) (ch : Fin ar → Shape) (p : Disclosure d (.parent id first second ar ch))
    (r : Residual n (.parent id first second ar ch)) :
    residualLaw f (.parent id first second ar ch) p r =
      (∏ i, residualLaw f (ch i) (p.1 i) (r.1 i)) * (Fintype.card (Bits second.seedWidth) : ℝ≥0∞)⁻¹ := by
  obtain ⟨u,g⟩ := r
  rw [residualLaw, pair_apply, samplePi_apply, PMF.uniformOfFintype_apply]

/-- Put the two tape blocks back into the executable sender representation. -/
def assemble (code : Bits n → Message) : (s : Shape) → Disclosure d s → Residual n s → TwoPhaseTape
  | .source id first second, p, r => .source id (code r.1) ⟨first,p.2⟩ ⟨second,r.2⟩
  | .parent id first second ar ch, p, r => .parent id ⟨first,p.2⟩ ⟨second,r.2⟩ ar
      (fun i => assemble code (ch i) (p.1 i) (r.1 i))

/-- The original complete native sampler discloses its first images and
first seeds, then samples independent residual fibers and second seeds. -/
theorem native_sample (f : Bits n → Bits d) (code : Bits n → Message) (s : Shape) :
    s.sample code = (publicLaw f s).bind fun p => (residualLaw f s p).map (assemble code s p) := by
  induction s with
  | source id first second =>
    simp only [Shape.sample, sampleSeed, publicLaw, residualLaw, assemble, PMF.map_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.bind_bind]
    rw [← source_resample f]
    simp only [PMF.bind_bind]
    apply congrArg
    funext y
    exact PMF.bind_comm _ _ _
  | parent id first second ar ch ih =>
    let p := fun i => publicLaw f (ch i)
    let q := fun i => residualLaw f (ch i)
    let joint := fun i => (p i).bind fun a => (q i a).map (a,·)
    have joint_eq : samplePi ar joint = (samplePi ar p).bind fun a =>
        (samplePi ar fun i => q i (a i)).map (fun b i => (a i,b i)) := by
      rw [show joint = fun i => (p i).bind (fun a => (q i a).map (a,·)) from rfl, samplePi_bind]
      simp only [samplePi_map]
    have child_eq : sampleTuple ar (fun i => (ch i).sample code) =
        (samplePi ar p).bind fun a => (samplePi ar fun i => q i (a i)).map
          (fun b i => assemble code (ch i) (a i) (b i)) := by
      calc
        _ = (samplePi ar joint).map (fun u i => assemble code (ch i) (u i).1 (u i).2) := by
          let g (i : Fin ar) (u : Disclosure d (ch i) × Residual n (ch i)) := assemble code (ch i) u.1 u.2
          have point : (fun i => (joint i).map (g i)) = fun i => (ch i).sample code := by
            funext i
            simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def, g, p, q]
            exact (ih i).symm
          exact ((samplePi_map joint g).trans ((samplePi_const ar _).trans (congrArg (sampleTuple ar) point))).symm
        _ = _ := by rw [joint_eq]; simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp only [Shape.sample, child_eq, publicLaw, residualLaw, assemble, sampleSeed, PMF.bind_bind,
      PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    apply congrArg
    funext a
    simp only [q]
    exact PMF.bind_comm _ _ _

/-- The first job tree can be computed from the disclosable block alone. -/
def firstFromDisclosure (wire : Bits d → Message) : (s : Shape) → Disclosure d s → NativeHonestTree.Tree
  | .source id first _, p => .leaf ⟨id,first,.source (wire p.1),p.2⟩
  | .parent id first _ ar ch, p => NativeHonestTree.Tree.join id first p.2 ar (fun i => firstFromDisclosure wire (ch i) (p.1 i))

/-- Every supported residual tape has exactly the disclosed first job tree.
Consequently the receiver's adaptive first prefix can be evaluated on the
disclosure before sampling any residual preimages or second seeds. -/
theorem firstTree_assemble (f : Bits n → Bits d) (code : Bits n → Message) (image : Message → Message)
    (wire : Bits d → Message) (image_wire : ∀ x, image (code x) = wire (f x)) (s : Shape)
    (p : Disclosure d s) (r : Residual n s) (hp : p ∈ (publicLaw f s).support)
    (hr : r ∈ (residualLaw f s p).support) :
    (assemble code s p r).firstTree image = firstFromDisclosure wire s p := by
  induction s with
  | source id first second =>
    obtain ⟨y,g⟩ := p
    obtain ⟨x,e⟩ := r
    have pub : y ∈ (imageLaw f).support := (pair_support ..).1 hp |>.1
    have rem : x ∈ (sourcePosterior f y).support := (pair_support ..).1 hr |>.1
    have same := (sourcePosterior_support f y pub x).1 rem
    simp only [assemble, TwoPhaseTape.firstTree, firstFromDisclosure, image_wire, same]
  | parent id first second ar ch ih =>
    obtain ⟨p,g⟩ := p
    obtain ⟨r,e⟩ := r
    have pub : ∀ i, p i ∈ (publicLaw f (ch i)).support :=
      (samplePi_support ..).1 ((pair_support ..).1 hp |>.1)
    have rem : ∀ i, r i ∈ (residualLaw f (ch i) (p i)).support :=
      (samplePi_support ..).1 ((pair_support ..).1 hr |>.1)
    simp only [assemble, TwoPhaseTape.firstTree, firstFromDisclosure]
    exact congrArg (NativeHonestTree.Tree.join id first g ar) (funext fun i => ih i _ _ (pub i) (rem i))

/-- Read the first disclosure from the first jobs and their native completion log. -/
def firstOpeningOnTree (records : List Done) : NativeHonestTree.Tree → Option TwoPhaseCommitment.FirstTree
  | .leaf j => do
    let d ← records.find? (fun d => d.id == j.id)
    match j.input with
    | .source y => pure (.leaf d.record y)
    | .children _ => none
  | .parent j ar ch => do
    let d ← records.find? (fun d => d.id == j.id)
    let children ← (List.ofFn fun i => firstOpeningOnTree records (ch i)).mapM (fun o => o)
    if len : children.length = ar then
      pure (.parent d.record ar fun i => children.get (Fin.cast len.symm i))
    else none

theorem firstOpening_eq_firstTree (t : TwoPhaseTape) (image : Message → Message) (records : List Done) :
    t.firstOpening image records = firstOpeningOnTree records (t.firstTree image) := by
  induction t with
  | source => rfl
  | parent id p q ar ch ih =>
    simp only [TwoPhaseTape.firstTree, NativeHonestTree.Tree.join, Job.parent, TwoPhaseTape.firstOpening,
      firstOpeningOnTree, ← ih]

theorem firstOpening_assemble (f : Bits n → Bits d) (code : Bits n → Message) (image : Message → Message)
    (wire : Bits d → Message) (image_wire : ∀ x, image (code x) = wire (f x)) (s : Shape)
    (p : Disclosure d s) (r : Residual n s) (hp : p ∈ (publicLaw f s).support)
    (hr : r ∈ (residualLaw f s p).support) (records : List Done) :
    (assemble code s p r).firstOpening image records = firstOpeningOnTree records (firstFromDisclosure wire s p) := by
  rw [firstOpening_eq_firstTree, firstTree_assemble f code image wire image_wire s p r hp hr]

section Scheduled

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))

abbrev selectedShape :=
  tree (d n) (selected A ((ProtocolGrid.schedule K f).inputPred n+1)) normal (Nat.zero_lt_succ _)

theorem selected_nativeTape :
    let shape := selectedShape K f normal A
    let code := pad (m := n) (inputWidth n (d n))
    (PMF.uniformOfFintype _).map (MembershipTape.nativeTape K f normal A) =
      (publicLaw (f n) shape).bind fun p => (residualLaw (f n) shape p).map (assemble code shape p) := by
  rw [MembershipTape.nativeTape_law, native_sample (f n)]

/-- Exact law of the executable selected sender coins. The shift, mask
seed, and fallback blocks retain their original independence. -/
theorem selected_sender :
    let S := (ProtocolGrid.schedule K f).setup n
    let N := (ProtocolGrid.schedule K f).inputPred n+1
    let shape := selectedShape K f normal A
    let code := pad (m := n) (inputWidth n (d n))
    (PMF.uniformOfFintype _).map (fun s => (S.sigma s, S.seed s, MembershipTape.nativeCoins K f normal A s)) =
      (PMF.uniformOfFintype (Bits N)).bind fun σ =>
        (PMF.uniformOfFintype (Bits S.seedWidth)).bind fun seed =>
          (publicLaw (f n) shape).bind fun p => (residualLaw (f n) shape p).bind fun r =>
            (PMF.uniformOfFintype (Bits N)).bind fun first =>
              (PMF.uniformOfFintype (Bits N)).map fun second => (σ,seed,assemble code shape p r,first,second) := by
  dsimp only
  rw [MembershipTape.sender_law, native_sample (f n)]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

end Scheduled

end
end OwfCommit.NativeDisclosures
