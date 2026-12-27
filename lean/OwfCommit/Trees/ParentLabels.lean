import OwfCommit.Recording.Coverage.TreeCandidates
import OwfCommit.Trees.NodeLabels
import OwfCommit.Binding.CausalIH

/-! At a parent, compatible IH outputs are exactly the recursively
constructed first-phase candidates. The full label set is fixed by the
child lists before the parent receives its fresh rows. -/
namespace OwfCommit.ParentLabels

open HonestOpening NativeHonestTree NativeTape.Reader InteractiveHashing NativeSenderOpening
open TreeCandidates CausalIH
open scoped Classical ENNReal
noncomputable section

variable {m : ℕ} (width : Fin m → ℕ)

/-- Child fields retain their actual public widths. -/
abbrev Tuple := (j : Fin m) → Bits (width j)

def serialize (tuple : Tuple width) : Message := (List.ofFn fun j => List.ofFn (tuple j)).flatten

/-- Enumerate the child tuples with at most `v` entries outside their
respective lists. This enumeration is independent of the parent wire. -/
def thresholdTuples (v : ℕ) (childLists : Fin m → Finset Message) : Finset (Tuple width) :=
  Finset.univ.filter fun tuple => m ≤ (Finset.univ.filter fun j => List.ofFn (tuple j) ∈ childLists j).card + v

variable (N : NodeSpec) (v : ℕ) (childLists : Fin m → Finset Message)

def labelSet : Finset (Bits (N.outputWidth + N.challenges)) :=
  NodeLabels.labels N (thresholdTuples width v childLists) (serialize width)

theorem card_labelSet : (labelSet width N v childLists).card ≤
    (thresholdTuples width v childLists).card * 2^N.seedWidth :=
  NodeLabels.card_labels N (thresholdTuples width v childLists) (serialize width)

/-- Cancel the full seed space against the native label width. This also
applies to a zero-width hash without changing the verification condition. -/
theorem labelDensity_le : labelDensity (labelSet width N v childLists) ≤
    ((thresholdTuples width v childLists).card : ℝ) / (2 : ℝ)^N.hashWidth := by
  have widths : N.outputWidth + N.challenges = N.seedWidth + N.hashWidth := by
    have out := N.outputFit
    have hash := N.hashFit
    unfold NodeSpec.challenges NodeSpec.seedWidth
    omega
  have size : ((labelSet width N v childLists).card : ℝ) ≤
      ((thresholdTuples width v childLists).card : ℝ) * (2 : ℝ)^N.seedWidth := by
    exact_mod_cast card_labelSet width N v childLists
  have denominator : (2 : ℝ)^(N.outputWidth + N.challenges) = (2 : ℝ)^N.seedWidth * (2 : ℝ)^N.hashWidth := by
    rw [← pow_add,widths]
  unfold labelDensity
  rw [denominator]
  calc
    _ ≤ ((thresholdTuples width v childLists).card : ℝ) * (2 : ℝ)^N.seedWidth /
        ((2 : ℝ)^N.seedWidth * (2 : ℝ)^N.hashWidth) :=
      div_le_div_of_nonneg_right size (by positivity)
    _ = _ := by field_simp

theorem hnorvMean_le : hnorvMean (m := N.challenges) (k := N.outputWidth) (labelSet width N v childLists) ≤
    ENNReal.ofReal (24 + (2 : ℝ)^(N.outputWidth+1) *
      (((thresholdTuples width v childLists).card : ℝ) / (2 : ℝ)^N.hashWidth)) := by
  unfold hnorvMean
  apply ENNReal.ofReal_le_ofReal
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (labelDensity_le width N v childLists)
    (show 0 ≤ (2 : ℝ)^(N.outputWidth+1) by positivity))

/-- Evaluate the exact native label check on a completed triangular
transcript. No guessed or recorded parent index enters the candidate set. -/
def completedWords (H : Primitives) (τ : PublicTranscript N.challenges N.outputWidth) : Finset Message :=
  (Finset.univ.filter fun z : Bits N.outputWidth =>
    ∃ tuple ∈ thresholdTuples width v childLists,
      (serialize width tuple).length = N.inputWidth ∧
      ∃ seed : Bits N.seedWidth, verifyWireLabel N.challenges N.outputWidth (encodeFrom 0 τ) (List.ofFn z)
        (List.ofFn seed ++ H.nodeHash N.hashWidth (List.ofFn seed) (serialize width tuple)) = true).image List.ofFn

theorem mem_completedWords_iff (H : Primitives) (realHash : NodePrimitives H)
    (τ : PublicTranscript N.challenges N.outputWidth) (z : Bits N.outputWidth) :
    List.ofFn z ∈ completedWords width N v childLists H τ ↔ lookup τ z ∈ labelSet width N v childLists := by
  rw [labelSet,NodeLabels.lookup_mem_iff _ _ _ H realHash τ z,completedWords]
  constructor
  · intro h
    obtain ⟨other,live,same⟩ := Finset.mem_image.mp h
    obtain rfl := List.ofFn_injective same
    exact (Finset.mem_filter.mp live).2
  · intro h
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem completedWords_card (H : Primitives) (realHash : NodePrimitives H)
    (τ : PublicTranscript N.challenges N.outputWidth) :
    (completedWords width N v childLists H τ).card = compatibleCount (labelSet width N v childLists) τ := by
  have same : completedWords width N v childLists H τ =
      (Finset.univ.filter fun z => lookup τ z ∈ labelSet width N v childLists).image List.ofFn := by
    ext word
    constructor
    · intro mem
      obtain ⟨z,live,rfl⟩ := Finset.mem_image.mp (show word ∈
        (Finset.univ.filter fun z : Bits N.outputWidth => _).image List.ofFn from mem)
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_completedWords_iff width N v childLists H realHash τ z).mp (Finset.mem_image.mpr ⟨z,live,rfl⟩)⟩,rfl⟩
    · intro mem
      obtain ⟨z,live,rfl⟩ := Finset.mem_image.mp mem
      exact (mem_completedWords_iff width N v childLists H realHash τ z).mpr (Finset.mem_filter.mp live).2
  rw [same,Finset.card_image_of_injective _ List.ofFn_injective,compatibleCount]

section Recursive

variable (H : Primitives) (wire : ℕ → Option Transcript) (outside : List ℕ → ℕ)
  (saved : ℕ → Finset Message) (id : ℕ) (N N' : NodeSpec) (children : Fin m → Shape) (path : List ℕ)

private abbrev childWidths := fun j => (firstSpec (children j)).outputWidth
private abbrev childrenAt := fun j => candidates H wire outside saved (children j) (path ++ [j.val])

/-- On a real completed triangular wire the recursive parent's list is
exactly the fixed-set candidate list from the finished children. -/
theorem parent_eq_completed (τ : PublicTranscript N.challenges N.outputWidth)
    (read : wire id = some (encodeFrom 0 τ)) :
    candidates H wire outside saved (.parent id N N' m children) path =
      completedWords (childWidths children) N (outside path) (childrenAt H wire outside saved children path) H τ := by
  rw [candidates,read,completedWords]
  apply congrArg (Finset.image (List.ofFn : Bits N.outputWidth → Message))
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,thresholdTuples,serialize]
  constructor
  · rintro ⟨tuple,sz,check,threshold⟩
    exact ⟨tuple,threshold,sz,check⟩
  · rintro ⟨tuple,threshold,sz,check⟩
    exact ⟨tuple,sz,check,threshold⟩

theorem parent_mem_iff (realHash : NodePrimitives H) (τ : PublicTranscript N.challenges N.outputWidth)
    (read : wire id = some (encodeFrom 0 τ)) (z : Bits N.outputWidth) :
    List.ofFn z ∈ candidates H wire outside saved (.parent id N N' m children) path ↔
      lookup τ z ∈ labelSet (childWidths children) N (outside path) (childrenAt H wire outside saved children path) := by
  rw [parent_eq_completed H wire outside saved id N N' children path τ read]
  exact mem_completedWords_iff _ _ _ _ H realHash τ z

theorem parent_card (realHash : NodePrimitives H) (τ : PublicTranscript N.challenges N.outputWidth)
    (read : wire id = some (encodeFrom 0 τ)) :
    (candidates H wire outside saved (.parent id N N' m children) path).card =
      compatibleCount (labelSet (childWidths children) N (outside path) (childrenAt H wire outside saved children path)) τ := by
  rw [parent_eq_completed H wire outside saved id N N' children path τ read]
  exact completedWords_card _ _ _ _ H realHash τ

end Recursive

section Chronological

variable (H : Primitives) (outside : List ℕ → ℕ) (saved : ℕ → Finset Message)

/-- A subtree reads only its own completed job IDs. -/
theorem wireCongr (a b : ℕ → Option Transcript) (layout : Shape) (path : List ℕ)
    (same : ∀ id ∈ layout.ids, a id = b id) :
    candidates H a outside saved layout path = candidates H b outside saved layout path := by
  induction layout generalizing path with
  | source => rfl
  | parent id N N' arity children ih =>
    have atRoot : a id = b id := same id (by simp [Shape.ids])
    have atChild (j : Fin arity) : candidates H a outside saved (children j) (path ++ [j.val]) =
        candidates H b outside saved (children j) (path ++ [j.val]) :=
      ih j _ (fun k mem => same k (List.mem_cons_of_mem _ (List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,mem⟩)))
    simp only [candidates,atRoot,atChild]

variable (wire : ℕ → Option Transcript) (id : ℕ) (N N' : NodeSpec) (children : Fin m → Shape) (path : List ℕ)

/-- The new measured parent wire is installed at its own job ID. All
other public wire entries still come from the earlier prefix. -/
def afterParent (τ : PublicTranscript N.challenges N.outputWidth) : Finset Message :=
  candidates H (Function.update wire id (some (encodeFrom 0 τ))) outside saved (.parent id N N' m children) path

/-- A completed parent cannot change the label set fixed by the children
before its first row, because its scheduled ID is distinct from theirs. -/
theorem afterParent_eq_completed (distinct : (Shape.parent id N N' m children).ids.Nodup)
    (τ : PublicTranscript N.challenges N.outputWidth) :
    afterParent H outside saved wire id N N' children path τ =
      completedWords (childWidths children) N (outside path) (childrenAt H wire outside saved children path) H τ := by
  unfold afterParent
  let newWire := Function.update wire id (some (encodeFrom 0 τ))
  change candidates H newWire outside saved (.parent id N N' m children) path = _
  rw [parent_eq_completed H newWire outside saved id N N' children path τ (Function.update_self _ _ _)]
  have stable : childrenAt H newWire outside saved children path = childrenAt H wire outside saved children path := by
    funext j
    apply wireCongr H outside saved
    intro k member
    apply Function.update_of_ne
    intro same
    subst k
    have fresh := (List.nodup_cons.mp distinct).1
    exact fresh (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,member⟩)
  rw [stable]

end Chronological

section Expectation

variable {X : Type} (C : Circuit) (live : Transcript → Bool) (offset : ℕ)
  (μ : PMF (Option (X × WireState C))) (H : Primitives) (realHash : NodePrimitives H)
  (childSets : X → Fin m → Finset Message)

include realHash in
/-- The conditional fixed-set bound for the physical parent node. The
history fixes its child lists before sampling the native fresh rows.
Aborts keep their original probability and score zero. -/
theorem native_mean (c : ℝ) (classicalIH : ClassicalFixedSet N.challenges N.outputWidth c) :
    expect (wireAfterPrefix C live offset N.challenges N.outputWidth 0 μ)
      (prefixScore fun h τ => ((completedWords width N v (childSets h) H τ).card : ℝ≥0∞)) ≤
      expect μ (fun p => p.elim 0 fun x => hnorvMean (labelSet width N v (childSets x.1))) := by
  simp only [completedWords_card _ _ _ _ H realHash]
  exact (wire_hnorv_bounds C live offset N.challenges N.outputWidth 0 μ
    (fun h => labelSet width N v (childSets h)) c classicalIH).1

end Expectation

section NativeRecursive

variable {X : Type} (C : Circuit) (live : Transcript → Bool) (offset : ℕ)
  (μ : PMF (Option (X × WireState C))) (H : Primitives) (realHash : NodePrimitives H)
  (outside : List ℕ → ℕ) (saved : X → ℕ → Finset Message) (priorWires : X → ℕ → Option Transcript)
  (id : ℕ) (N N' : NodeSpec) (children : Fin m → Shape) (path : List ℕ)

include realHash in
/-- On the actual fresh-row kernel, score the recursively constructed list
after inserting the parent wire. The expected bound uses exactly the
pre-parent lists on the original input law. -/
theorem native_parent_mean (distinct : (Shape.parent id N N' m children).ids.Nodup)
    (c : ℝ) (classicalIH : ClassicalFixedSet N.challenges N.outputWidth c) :
    expect (wireAfterPrefix C live offset N.challenges N.outputWidth 0 μ)
      (prefixScore fun h τ => (afterParent H outside (saved h) (priorWires h) id N N' children path τ).card) ≤
      expect μ (fun p => p.elim 0 fun x => hnorvMean
        (labelSet (childWidths children) N (outside path) (childrenAt H (priorWires x.1) outside (saved x.1) children path))) := by
  simp only [afterParent_eq_completed H outside _ _ id N N' children path distinct]
  exact native_mean (childWidths children) N (outside path) C live offset μ H realHash
    (fun h => childrenAt H (priorWires h) outside (saved h) children path) c classicalIH

end NativeRecursive

end
end OwfCommit.ParentLabels
