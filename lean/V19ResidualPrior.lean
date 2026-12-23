import V19NativeDisclosures
import V19SecondNative
import V19ParsedOpening

/-! Transport the actual shape-indexed conditional sampler to the tapes
used by the opened second-phase hiding induction. -/
namespace OwfCommit.V19ResidualPrior

open NativeHonestTree NativeNodeHiding V19Parameters V19NativeDisclosures V19OpenedRecursion
open V19OpenedPosterior V19SourceHiding
open V19RecursiveHiding (thresholdAt thresholdAt_selected)
open TwoPhaseCommitment (FirstTree)
open scoped Classical ENNReal

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Disclosure Residual V19OpenedRecursion.Tape

variable {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
  (roots : ℕ) (normal : output n 0 < n)

abbrev regularShape (level id : ℕ) : Shape := Shape.regular (widths d (selected A roots) normal) level id

private theorem secondSpec (l : ℕ) (small : l < depth n) :
    (widths d (selected A roots) normal (l+1)).2 = internal n l (thresholdAt A l) true := by
  simp only [widths, dite_eq_left small, thresholdAt_selected A roots small]

private def seedEquiv {S T : NodeSpec} (eq : S = T) : Bits S.seedWidth ≃ Bits T.seedWidth :=
  Equiv.cast (congrArg (fun N => Bits N.seedWidth) eq)

/-- A selected regular residual tape has exactly the shapes and seed widths
of the standalone second-phase induction tape. -/
def regularEquiv : (level id : ℕ) → level ≤ depth n →
    Residual n (regularShape A roots normal level id) ≃ Tape A roots normal level
  | 0, _, _ => Equiv.refl _
  | l+1, id, valid =>
    Equiv.prodCongr (Equiv.piCongrRight fun i : Fin 7 =>
      regularEquiv l (id+1+i.val*subtreeSize l) (Nat.le_of_succ_le valid))
      (seedEquiv (secondSpec A roots normal l valid))

private theorem nodeCast {S T : NodeSpec} (eq : S = T) (g : Bits S.seedWidth) :
    (⟨S,g⟩ : NodeTape) = ⟨T,seedEquiv eq g⟩ := by cases eq; rfl

/-- The residual equivalence is the executable second-phase tape reader on
an assembled native subtree. -/
theorem regular_read (l id : ℕ) (valid : l ≤ depth n)
    (p : Disclosure d (regularShape A roots normal l id)) (x : Residual n (regularShape A roots normal l id)) :
    V19SecondNative.read A roots normal l
      (assemble (pad (m := n) (inputWidth n d)) (regularShape A roots normal l id) p x) =
      regularEquiv A roots normal l id valid x := by
  induction l generalizing id with
  | zero =>
    exact V19SecondNative.read_source_padded A roots normal id x.1 ⟨(widths d (selected A roots) normal 0).1,p.2⟩ x.2
  | succ l ih =>
    let W := widths d (selected A roots) normal
    let next (i : Fin 7) := id+1+i.val*subtreeSize l
    let ch (i : Fin 7) := assemble (pad (m := n) (inputWidth n d))
      (regularShape A roots normal l (next i)) (p.1 i) (x.1 i)
    change V19SecondNative.read A roots normal (l+1) (.parent id ⟨(W (l+1)).1,p.2⟩ ⟨(W (l+1)).2,x.2⟩ 7 ch) = _
    erw [nodeCast (secondSpec A roots normal l valid) x.2, V19SecondNative.read_parent_seeds]
    apply Prod.ext
    · funext i
      exact ih (next i) (Nat.le_of_succ_le valid) (p.1 i) (x.1 i)
    · rfl

/-- Equality of the disclosed original image at every ordered leaf. -/
def Images : {l : ℕ} → (id : ℕ) → Disclosure d (regularShape A roots normal l id) →
    Opening A roots normal l → Prop
  | _, _, p, .leaf y _ => p.1 = y
  | l+1, id, p, .parent ch _ => ∀ i, Images (id+1+i.val*subtreeSize l) (p.1 i) (ch i)

private theorem pair_left {X Y : Type} {p : PMF X} {q : X → PMF Y} {z : X × Y}
    (supported : z ∈ (p.bind fun a => (q a).map (a,·)).support) : z.1 ∈ p.support := by
  obtain ⟨a,ha,hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 supported
  obtain ⟨b,_,same⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  exact congrArg Prod.fst same ▸ ha

/-- A first opening emitted from the supported tape reconstructs precisely
the disclosure images retained by the residual sampler. -/
theorem regular_images_of_opening {l : ℕ} (id : ℕ)
    (p : Disclosure d (regularShape A roots normal l id))
    (x : Residual n (regularShape A roots normal l id))
    (hp : p ∈ (publicLaw f (regularShape A roots normal l id)).support)
    (hx : x ∈ (residualLaw f (regularShape A roots normal l id) p).support)
    (o : Opening A roots normal l) (log : List Done) {pub : FirstTree}
    (first : (assemble (pad (m := n) (inputWidth n d)) (regularShape A roots normal l id) p x).firstOpening
      (image f) log = some pub) (agreement : o.imagesAgree A roots normal pub) :
    Images A roots normal id p o := by
  induction o generalizing id pub with
  | leaf y node =>
    let W := widths d (selected A roots) normal
    obtain ⟨record,_,rfl⟩ := V19ParsedOpening.leafOpen (image f) log
      (pad (inputWidth n d) x.1) ⟨(W 0).1,p.2⟩ ⟨(W 0).2,x.2⟩ first
    have hxw := (sourcePosterior_support f p.1 (pair_left hp) x.1).1 (pair_left hx)
    have m : image f (pad (inputWidth n d) x.1) = pad (inputWidth n d) y := agreement
    rw [image_pad, hxw] at m
    have bits := congrArg (InteractiveHashing.decodeBits (inputWidth n d)) m
    have result := (decodeBits_pad (Nat.le_max_right n d) p.1).symm.trans
      (bits.trans (decodeBits_pad (Nat.le_max_right n d) y))
    exact (paddedValue n d).injective (Option.some.inj result)
  | @parent l children node ih =>
    let W := widths d (selected A roots) normal
    let next (i : Fin 7) := id+1+i.val*subtreeSize l
    let shape := fun i => regularShape A roots normal l (next i)
    let ch := fun i => assemble (pad (m := n) (inputWidth n d)) (shape i) (p.1 i) (x.1 i)
    obtain ⟨record,pubs,_,rfl,sub⟩ := V19ParsedOpening.parentOpen (image f) log
      ⟨(W (l+1)).1,p.2⟩ ⟨(W (l+1)).2,x.2⟩ ch first
    have support : ∀ i, p.1 i ∈ (publicLaw f (shape i)).support := (samplePi_support ..).1 (pair_left hp)
    have remain : ∀ i, x.1 i ∈ (residualLaw f (shape i) (p.1 i)).support := (samplePi_support ..).1 (pair_left hx)
    obtain ⟨_,words⟩ := agreement
    intro i
    exact ih i (next i) _ _ (support i) (remain i) (sub i) (words i)

/-- The actual conditional residual mass is the recursive fiber prior of
any opened tree that discloses these same ordered source images. -/
theorem regular_mass {l : ℕ} (id : ℕ) (valid : l ≤ depth n)
    (p : Disclosure d (regularShape A roots normal l id))
    (supported : p ∈ (publicLaw f (regularShape A roots normal l id)).support)
    (o : Opening A roots normal l) (same : Images A roots normal id p o)
    (x : Residual n (regularShape A roots normal l id)) :
    (residualLaw f (regularShape A roots normal l id) p x).toReal =
      fiberPrior A roots normal o (regularEquiv A roots normal l id valid x) := by
  induction o generalizing id with
  | leaf y node =>
    have pub : p.1 ∈ (imageLaw f).support := pair_left supported
    have word : p.1 = y := same
    erw [residual_source, ENNReal.toReal_mul, sourcePosterior_real f _ pub]
    change uniformOn (sourceFiber f p.1) x.1 *
      ((Fintype.card (Bits (source A roots normal true).seedWidth) : ℝ≥0∞)⁻¹).toReal = _
    simp only [word, ENNReal.toReal_inv, ENNReal.toReal_natCast, fiberPrior, regularEquiv,
      div_eq_mul_inv]
    rfl
  | @parent l children node ih =>
    let W := widths d (selected A roots) normal
    let next (i : Fin 7) := id+1+i.val*subtreeSize l
    let shape := fun i => regularShape A roots normal l (next i)
    have pub : ∀ i, p.1 i ∈ (publicLaw f (shape i)).support :=
      (samplePi_support ..).1 (pair_left supported)
    have correct (i : Fin 7) : Images A roots normal (next i) (p.1 i) (children i) := same i
    erw [residual_parent, ENNReal.toReal_mul, ENNReal.toReal_prod]
    have product : (∏ i, (residualLaw f (shape i) (p.1 i) (x.1 i)).toReal) =
        ∏ i, fiberPrior A roots normal (children i)
          (regularEquiv A roots normal l (next i) (Nat.le_of_succ_le valid) (x.1 i)) := by
      exact Finset.prod_congr rfl fun i _ => ih i (next i) (Nat.le_of_succ_le valid) _ (pub i) (correct i) _
    change (∏ i, (residualLaw f (shape i) (p.1 i) (x.1 i)).toReal) *
      ((Fintype.card (Bits (W (l+1)).2.seedWidth) : ℝ≥0∞)⁻¹).toReal = _
    rw [product]
    simp only [fiberPrior, regularEquiv, div_eq_mul_inv]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, W, secondSpec A roots normal l valid, next]
    rfl

variable {messages : Finset Message} (Q : ClassicalInteraction.ReplyPolicy messages)

theorem regular_opened_mass {l : ℕ} (id : ℕ) (valid : l ≤ depth n)
    (p : Disclosure d (regularShape A roots normal l id))
    (supported : p ∈ (publicLaw f (regularShape A roots normal l id)).support)
    (o : Opening A roots normal l) (same : Images A roots normal id p o)
    (pos : 0 < ∑ u, opened A roots normal Q o u) (x : Residual n (regularShape A roots normal l id)) :
    (residualLaw f (regularShape A roots normal l id) p x).toReal =
      normalize (opened A roots normal Q o) (regularEquiv A roots normal l id valid x) := by
  rw [normalize_opened A roots normal Q o pos]
  exact regular_mass A roots normal id valid p supported o same x

abbrev rootShape (positive : 0 < roots) := tree d (selected A roots) normal positive

abbrev RootTape (positive : 0 < roots) :=
  (Fin roots → Tape A roots normal (depth n)) × Bits (V19RootReplay.phaseSpec positive A true).seedWidth

/-- The root residual consists of all regular residual subtrees and the
fresh second-phase root seed. -/
def rootEquiv (positive : 0 < roots) : Residual n (rootShape A roots normal positive) ≃ RootTape A roots normal positive :=
  Equiv.prodCongr (Equiv.piCongrRight fun i : Fin roots =>
    regularEquiv A roots normal (depth n) (1+i.val*subtreeSize (depth n)) le_rfl)
    (seedEquiv (V19RootReplay.phaseSpec_eq positive A true).symm)

theorem root_read (positive : 0 < roots) (p : Disclosure d (rootShape A roots normal positive))
    (x : Residual n (rootShape A roots normal positive)) :
    let t := assemble (pad (m := n) (inputWidth n d)) (rootShape A roots normal positive) p x
    (V19SecondNative.rootChildren A roots normal t, V19SecondNative.rootSeed A roots positive t) =
      rootEquiv A roots normal positive x := by
  dsimp only
  let root₁ := rootSpec n roots (selected A roots).2.2 positive false
  let root₂ := rootSpec n roots (selected A roots).2.2 positive true
  let next (i : Fin roots) := 1+i.val*subtreeSize (depth n)
  let ch (i : Fin roots) := assemble (pad (m := n) (inputWidth n d))
    (regularShape A roots normal (depth n) (next i)) (p.1 i) (x.1 i)
  let t := TwoPhaseTape.parent 0 ⟨root₁,p.2⟩ ⟨root₂,x.2⟩ roots ch
  change (V19SecondNative.rootChildren A roots normal t, V19SecondNative.rootSeed A roots positive t) = _
  have second_eq : root₂ = V19RootReplay.phaseSpec positive A true := (V19RootReplay.phaseSpec_eq positive A true).symm
  dsimp only [t]
  erw [V19SecondNative.rootChildren_parent, nodeCast second_eq x.2, V19SecondNative.rootSeed_parent]
  apply Prod.ext
  · funext i
    exact regular_read A roots normal (depth n) (next i) le_rfl (p.1 i) (x.1 i)
  · rfl

def rootPrior (positive : 0 < roots) (o : Fin roots → Opening A roots normal (depth n))
    (x : RootTape A roots normal positive) : ℝ :=
  (∏ i, normalize (opened A roots normal Q (o i)) (x.1 i)) /
    Fintype.card (Bits (V19RootReplay.phaseSpec positive A true).seedWidth)

private theorem same_children {ar : ℕ} {top top' : HonestOpening.NodeRecord} {u v : Fin ar → FirstTree}
    (eq : FirstTree.parent top ar u = .parent top' ar v) : u = v := by
  let read : FirstTree → Option (Fin ar → FirstTree)
    | .leaf .. => none
    | .parent _ m ch => if same : ar = m then some (fun i => ch (Fin.cast same i)) else none
  have found := congrArg read eq
  simpa only [read, dite_eq_left rfl, Fin.cast_refl, id_eq, Option.some.injEq] using found

theorem root_images_of_opening (positive : 0 < roots)
    (p : Disclosure d (rootShape A roots normal positive)) (x : Residual n (rootShape A roots normal positive))
    (hp : p ∈ (publicLaw f (rootShape A roots normal positive)).support)
    (hx : x ∈ (residualLaw f (rootShape A roots normal positive) p).support)
    (o : Fin roots → Opening A roots normal (depth n)) (log : List Done) (top : HonestOpening.NodeRecord)
    (pubs : Fin roots → FirstTree)
    (first : (assemble (pad (m := n) (inputWidth n d)) (rootShape A roots normal positive) p x).firstOpening
      (image f) log = some (.parent top roots pubs))
    (agreement : ∀ i, (o i).imagesAgree A roots normal (pubs i)) :
    ∀ i : Fin roots, Images A roots normal (1+i.val*subtreeSize (depth n)) (p.1 i) (o i) := by
  let next (i : Fin roots) := 1+i.val*subtreeSize (depth n)
  let shape := fun i => regularShape A roots normal (depth n) (next i)
  let ch := fun i => assemble (pad (m := n) (inputWidth n d)) (shape i) (p.1 i) (x.1 i)
  let root₁ := rootSpec n roots (selected A roots).2.2 positive false
  let root₂ := rootSpec n roots (selected A roots).2.2 positive true
  obtain ⟨r,child,_,found,each⟩ := V19ParsedOpening.parentOpen (image f) log ⟨root₁,p.2⟩ ⟨root₂,x.2⟩ ch first
  have equal := same_children found
  have support : ∀ i, p.1 i ∈ (publicLaw f (shape i)).support := (samplePi_support ..).1 (pair_left hp)
  have remain : ∀ i, x.1 i ∈ (residualLaw f (shape i) (p.1 i)).support := (samplePi_support ..).1 (pair_left hx)
  intro i
  exact regular_images_of_opening A roots normal (next i) (p.1 i) (x.1 i) (support i) (remain i) (o i) log
    (each i) ((congrFun equal i) ▸ agreement i)

theorem root_opened_mass (positive : 0 < roots) (p : Disclosure d (rootShape A roots normal positive))
    (supported : p ∈ (publicLaw f (rootShape A roots normal positive)).support)
    (o : Fin roots → Opening A roots normal (depth n))
    (same : ∀ i : Fin roots, Images A roots normal (1+i.val*subtreeSize (depth n)) (p.1 i) (o i))
    (pos : ∀ i, 0 < ∑ u, opened A roots normal Q (o i) u)
    (x : Residual n (rootShape A roots normal positive)) :
    (residualLaw f (rootShape A roots normal positive) p x).toReal =
      rootPrior A roots normal Q positive o (rootEquiv A roots normal positive x) := by
  let next (i : Fin roots) := 1+i.val*subtreeSize (depth n)
  let ch := fun i => regularShape A roots normal (depth n) (next i)
  let root₁ := rootSpec n roots (selected A roots).2.2 positive false
  let root₂ := rootSpec n roots (selected A roots).2.2 positive true
  have pub : ∀ i, p.1 i ∈ (publicLaw f (ch i)).support := (samplePi_support ..).1 (pair_left supported)
  have eq := congrArg ENNReal.toReal (residual_parent f 0 root₁ root₂ roots ch p x)
  change (residualLaw f (.parent 0 root₁ root₂ roots ch) p x).toReal = _
  rw [eq, ENNReal.toReal_mul, ENNReal.toReal_prod]
  have product : (∏ i, (residualLaw f (ch i) (p.1 i) (x.1 i)).toReal) =
      ∏ i, normalize (opened A roots normal Q (o i))
        (regularEquiv A roots normal (depth n) (next i) le_rfl (x.1 i)) := by
    exact Finset.prod_congr rfl fun i _ => regular_opened_mass A roots normal Q (next i) le_rfl
      _ (pub i) (o i) (same i) (pos i) _
  rw [product]
  simp only [rootPrior, rootEquiv, div_eq_mul_inv,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, root₂, V19RootReplay.phaseSpec_eq, next]
  rfl

/-- One supported observed completion identifies the residual distribution
for every tape at this disclosure, including tapes of zero mass. -/
theorem root_mass_of_opening (positive : 0 < roots)
    (p : Disclosure d (rootShape A roots normal positive)) (observed : Residual n (rootShape A roots normal positive))
    (hp : p ∈ (publicLaw f (rootShape A roots normal positive)).support)
    (hr : observed ∈ (residualLaw f (rootShape A roots normal positive) p).support)
    (o : Fin roots → Opening A roots normal (depth n)) (log : List Done) (top : HonestOpening.NodeRecord)
    (pubs : Fin roots → FirstTree)
    (first : (assemble (pad (m := n) (inputWidth n d)) (rootShape A roots normal positive) p observed).firstOpening
      (image f) log = some (.parent top roots pubs))
    (agreement : ∀ i, (o i).imagesAgree A roots normal (pubs i))
    (pos : ∀ i, 0 < ∑ u, opened A roots normal Q (o i) u)
    (x : Residual n (rootShape A roots normal positive)) :
    (residualLaw f (rootShape A roots normal positive) p x).toReal =
      rootPrior A roots normal Q positive o (rootEquiv A roots normal positive x) :=
  root_opened_mass A roots normal Q positive p hp o
    (root_images_of_opening A roots normal positive p observed hp hr o log top pubs first agreement) pos x

/-- The same identification can be driven wholly by the first opening
computed from the disclosed block and its public completion log. -/
theorem root_mass_of_public_opening (positive : 0 < roots)
    (p : Disclosure d (rootShape A roots normal positive))
    (hp : p ∈ (publicLaw f (rootShape A roots normal positive)).support)
    (o : Fin roots → Opening A roots normal (depth n)) (log : List Done) (top : HonestOpening.NodeRecord)
    (pubs : Fin roots → FirstTree)
    (first : firstOpeningOnTree log (firstFromDisclosure (pad (m := d) (inputWidth n d))
        (rootShape A roots normal positive) p) = some (.parent top roots pubs))
    (agreement : ∀ i, (o i).imagesAgree A roots normal (pubs i))
    (pos : ∀ i, 0 < ∑ u, opened A roots normal Q (o i) u)
    (x : Residual n (rootShape A roots normal positive)) :
    (residualLaw f (rootShape A roots normal positive) p x).toReal =
      rootPrior A roots normal Q positive o (rootEquiv A roots normal positive x) := by
  obtain ⟨observed,hr⟩ := (residualLaw f (rootShape A roots normal positive) p).support_nonempty
  have emits := (firstOpening_assemble f (pad (m := n) (inputWidth n d)) (image f)
    (pad (m := d) (inputWidth n d)) (image_pad f) (rootShape A roots normal positive) p observed hp hr log).trans first
  exact root_mass_of_opening A roots normal Q positive p observed hp hr o log top pubs emits agreement pos x

private theorem map_equiv_apply {X Y : Type} (dist : PMF X) (e : X ≃ Y) (y : Y) :
    dist.map e y = dist (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp
  · intro x ne
    exact ite_eq_right (fun eq => ne (e.injective (eq.symm.trans (e.apply_symm_apply y).symm)))

theorem root_mapped_mass (positive : 0 < roots)
    (p : Disclosure d (rootShape A roots normal positive))
    (hp : p ∈ (publicLaw f (rootShape A roots normal positive)).support)
    (o : Fin roots → Opening A roots normal (depth n)) (log : List Done) (top : HonestOpening.NodeRecord)
    (pubs : Fin roots → FirstTree)
    (first : firstOpeningOnTree log (firstFromDisclosure (pad (m := d) (inputWidth n d))
        (rootShape A roots normal positive) p) = some (.parent top roots pubs))
    (agreement : ∀ i, (o i).imagesAgree A roots normal (pubs i))
    (pos : ∀ i, 0 < ∑ u, opened A roots normal Q (o i) u)
    (z : RootTape A roots normal positive) :
    (((residualLaw f (rootShape A roots normal positive) p).map (rootEquiv A roots normal positive)) z).toReal =
      rootPrior A roots normal Q positive o z := by
  rw [map_equiv_apply, root_mass_of_public_opening A roots normal Q positive p hp o log top pubs first agreement pos]
  rw [Equiv.apply_symm_apply]

/-- The typed opening chosen to witness a measured public context has no
effect on its residual law once its disclosed leaf images agree. -/
theorem rootPrior_eq_of_disclosed (positive : 0 < roots)
    (o o' : Fin roots → Opening A roots normal (depth n)) (publicWords : Fin roots → FirstTree)
    (left : ∀ i, (o i).imagesAgree A roots normal (publicWords i)) (right : ∀ i, (o' i).imagesAgree A roots normal (publicWords i))
    (pos : ∀ i, 0 < ∑ u, opened A roots normal Q (o i) u)
    (pos' : ∀ i, 0 < ∑ u, opened A roots normal Q (o' i) u) :
    rootPrior A roots normal Q positive o = rootPrior A roots normal Q positive o' := by
  funext x
  unfold rootPrior
  apply congrArg (fun z : ℝ => z / Fintype.card (Bits (V19RootReplay.phaseSpec positive A true).seedWidth))
  exact Finset.prod_congr rfl fun i _ => by
    rw [normalize_opened A roots normal Q (o i) (pos i), normalize_opened A roots normal Q (o' i) (pos' i),
      fiberPrior_eq_of_disclosed A roots normal (o i) (o' i) (publicWords i) (left i) (right i)]

end
end OwfCommit.V19ResidualPrior
