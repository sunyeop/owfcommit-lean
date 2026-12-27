import OwfCommit.Recording.Estimates.ReadInstrument
import OwfCommit.Trees.ExchangeGrammar

/-! A nonzero successful terminal Kraus entry has two verified opening
labels on the same native transcript. The actual reflected label determines
the observed branch-two witness. -/
namespace OwfCommit.TrialWitness

open Matrix CompilerTarget HonestOpening TwoPhaseCommitment NativeTreeProtocol
open SecondReadout ContinuationTrial NativeTape.Reader
open scoped Classical
noncomputable section

private theorem phase_diagonal {d : ℕ} (bits : List (Fin d → Bool)) (j : ℕ) :
    ∃ diag : Fin d → ℂ, phaseProduct bits j = Matrix.diagonal diag := by
  induction bits generalizing j with
  | nil => exact ⟨fun _ => 1, Matrix.diagonal_one.symm⟩
  | cons b bs ih =>
    cases j with
    | zero => exact ⟨fun _ => 1, Matrix.diagonal_one.symm⟩
    | succ j =>
      obtain ⟨diag,h⟩ := ih j
      rw [phaseProduct,h,XorHybrid.bitPhaseMatrix,Matrix.diagonal_mul_diagonal]
      exact ⟨_,rfl⟩

section Sector

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)} {test : OpeningTest}
  (D : Row A R n i test) (G : PhysicalReadout.Dilation test.dim)

private abbrev select {d : ℕ} (p : Fin d → Bool) := EdgeDephasing.selectionProjector p
private abbrev phase := phaseProduct (A.copies.honestOpening.shareLabels test n) D.shareIndex.val

private theorem factor_gate (b : Bool) :
    terminalGate D G b = D.sector G (!b) *
      (PhysicalReadout.reflect G * G.init * phase D * select D.accepted) * select (D.pick b) := by
  have init_select : D.sector G b * G.init = G.init * select (D.pick b) := G.init_select _
  have atPhase : select (D.pick b) * phase D = phase D * select (D.pick b) := by
    obtain ⟨diag,h⟩ := phase_diagonal (A.copies.honestOpening.shareLabels test n) D.shareIndex.val
    change select (D.pick b) * phaseProduct _ _ = phaseProduct _ _ * select (D.pick b)
    rw [h]
    simp only [EdgeDephasing.selectionProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    apply mul_comm
  have atAccepted : select (D.pick b) * select D.accepted = select D.accepted * select (D.pick b) := by
    simp only [EdgeDephasing.selectionProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    apply mul_comm
  calc
    _ = D.sector G (!b) * (PhysicalReadout.reflect G * (D.sector G b * G.init) *
        phase D * select D.accepted) := by simp only [terminalGate,Row.transitionGate,Matrix.mul_assoc]
    _ = D.sector G (!b) * (PhysicalReadout.reflect G * G.init *
        (select (D.pick b) * phase D) * select D.accepted) := by
      rw [init_select]
      simp only [Matrix.mul_assoc]
    _ = D.sector G (!b) * (PhysicalReadout.reflect G * G.init *
        phase D * (select (D.pick b) * select D.accepted)) := by
      rw [atPhase]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [atAccepted]; simp only [Matrix.mul_assoc]

/-- A nonzero transition entry certifies the exact input coordinate's
selected share and the output coordinate's opposite share. -/
theorem terminal_support {b : Bool} {j : Fin (Row.space G)} {k : Fin test.dim}
    (nonzero : terminalGate D G b j k ≠ 0) :
    D.pick b k = true ∧ D.pick (!b) (Row.system G j) = true := by
  rw [factor_gate D G b] at nonzero
  let M : Matrix (Fin (Row.space G)) (Fin test.dim) ℂ :=
    PhysicalReadout.reflect G * G.init * phase D * select D.accepted
  change (((Matrix.diagonal (fun a : Fin (Row.space G) =>
    if D.pick (!b) (Row.system G a) then (1 : ℂ) else 0) : Operator (Row.space G)) * M) *
      Matrix.diagonal (fun a : Fin test.dim => if D.pick b a then (1 : ℂ) else 0)) j k ≠ 0 at nonzero
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at nonzero
  constructor
  · cases h : D.pick b k
    · exact False.elim (nonzero (by simp [h]))
    · rfl
  · cases h : D.pick (!b) (Row.system G j)
    · exact False.elim (nonzero (by simp [h]))
    · rfl

/-- Decode the actual witness on each side of a nonzero Kraus entry.
The initial witness is an analysis of the selected sector's support. -/
theorem terminal_checked {b : Bool} {j : Fin (Row.space G)} {k : Fin test.dim}
    (nonzero : terminalGate D G b j k ≠ 0) :
    ∃ (measured initial : Message) (O : D.Checked (!b) measured) (I : D.Checked b initial),
      A.copies.copyWitness n (test.witness (Row.system G j)) i = some measured ∧
      A.copies.copyWitness n (test.witness k) i = some initial ∧
      D.firstString = some O.σ ∧ O.σ = I.σ := by
  obtain ⟨origin,opposite⟩ := terminal_support D G nonzero
  obtain ⟨measured,readO,⟨O⟩⟩ := D.checked_of_pick opposite
  obtain ⟨initial,readI,⟨I⟩⟩ := D.checked_of_pick origin
  exact ⟨measured,initial,O,I,readO,readI,O.firstString_eq D,O.same_first_string D I⟩

end Sector

section SourceLeaf

open NativeHonestTree

/-- A path identifies one actual leaf in the decoded branch-two witness.
The leaf pairs the previously committed image with its reflected preimage. -/
inductive SourceLeaf : HonestOpening.Tree → List ℕ → Message → Message → Prop where
  | here (p q : NodeRecord) (y x : Message) : SourceLeaf (.leaf p q y x) [] y x
  | child {m : ℕ} (p q : NodeRecord) (children : Fin m → HonestOpening.Tree) (j : Fin m)
      {path : List ℕ} {y x : Message} (leaf : SourceLeaf (children j) path y x) :
      SourceLeaf (.parent p q m children) (j.val :: path) y x

/-- The public first-phase tree supplies the image at the same leaf path. -/
def firstImageAt : List ℕ → FirstTree → Option Message
  | [], .leaf _ image => some image
  | j :: path, .parent _ m children => if inside : j < m then firstImageAt path (children ⟨j,inside⟩) else none
  | _, _ => none

theorem SourceLeaf.firstImage {t : HonestOpening.Tree} {path : List ℕ} {y x : Message}
    (leaf : SourceLeaf t path y x) : firstImageAt path (FirstTree.ofTree t) = some y := by
  induction leaf with
  | here => rfl
  | child p q children j leaf ih =>
    simpa only [FirstTree.ofTree,firstImageAt,dite_eq_left j.isLt,Fin.eta] using ih

theorem SourceLeaf.verifyImage {H : Primitives} {t : HonestOpening.Tree} {path : List ℕ} {y x : Message}
    (leaf : SourceLeaf t path y x) (verified : t.verify H = true) :
    H.image x = y := by
  induction leaf with
  | here => exact (NativeTreeOpening.verified_leaf_image verified).1
  | child p q children j leaf ih =>
    exact ih ((NativeTreeOpening.verified_second_parent verified).2 j)

private theorem SourceLeaf.firstWidth {t : HonestOpening.Tree} {path : List ℕ} {y x : Message}
    (leaf : SourceLeaf t path y x) (F : Shape) (u : ℕ)
    (width : Shape.widthLaw false u F) (verified : F.validFirst (FirstTree.ofTree t) = true) :
    y.length = u := by
  induction leaf generalizing F with
  | here p q y x =>
    cases F with
    | source id first second =>
      have size : y.length = first.inputWidth := by simpa [Shape.validFirst,FirstTree.ofTree] using
        (Bool.and_eq_true_iff.mp verified).2
      exact size.trans width
    | parent => simp [Shape.validFirst,FirstTree.ofTree] at verified
  | @child m p q children j path y x leaf ih =>
    cases F with
    | source => simp [Shape.validFirst,FirstTree.ofTree] at verified
    | parent id first second k sub =>
      by_cases eq : k = m
      · subst k
        simp [Shape.validFirst,FirstTree.ofTree] at verified
        exact ih (sub j) (width.2 j) (verified.2 j)
      · simp [Shape.validFirst,FirstTree.ofTree,eq] at verified

end SourceLeaf

section Shape

open NativeHonestTree ThresholdParameters

private def GuardsShape {H : Primitives} {input r₁ r₂ s r : ℕ}
    (T : TreeCode H input r₁ r₂ s r) (F : Shape) : Prop :=
  (∀ a, (T.firstWire a).length ≤ r₁ → F.validFirst a = true) ∧
  (∀ b, (T.secondWire b).length ≤ r₂ → F.validSecond b = true)

private theorem GuardsShape.changeRounds {H : Primitives} {input r₁ r₂ r₁' r₂' s r : ℕ}
    (h₁ : r₁ = r₁') (h₂ : r₂ = r₂') (T : TreeCode H input r₁ r₂ s r) (F : Shape)
    (guard : GuardsShape T F) : GuardsShape (h₁ ▸ h₂ ▸ T : TreeCode H input r₁' r₂' s r) F := by
  cases h₁
  cases h₂
  exact guard

private theorem guard_raw {H : Primitives} {input r₁ r₂ s r : ℕ}
    (T : TreeCode H input r₁ r₂ s r) (F : Shape) (hf hs) : GuardsShape (guardShape T F hf hs) F := by
  constructor
  · intro a size
    exact guardedWire_checked size rfl
  · intro b size
    exact guardedWire_checked size rfl

private theorem guard_normal {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1)) :
    GuardsShape (ProtocolGrid.normalCode f h target mask θ) (ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)) := by
  have original : GuardsShape (ThresholdParameters.code f θ h target mask) (ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)) := by
    unfold ThresholdParameters.code NativeTreeProtocol.checkedCode Program.checkedTreeCode
    exact guard_raw ..
  unfold ProtocolGrid.normalCode
  apply GuardsShape.changeRounds
  exact original

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {K : ProtocolGrid.KeyWire F}
  {f : FunctionFamily d} {n : ℕ}

private abbrev A := ProtocolGrid.schedule K f
variable {i : Fin ((A (K := K) (f := f)).copies.count n)} {R : PublicStop.Rule} {test : OpeningTest}
  (D : Row (ProtocolGrid.schedule K f) R n i test)

private abbrev component := ((A (K := K) (f := f)).copies.pair n i).1
private abbrev repetition := ((A (K := K) (f := f)).copies.pair n i).2
private abbrev code := Row.code (A := A (K := K) (f := f)) (n := n) (i := i)
private abbrev normal := (ProtocolGrid.normal_iff K f n).mp D.normal
private abbrev shape := ExchangeGrammar.shapeAt K f n (normal D) (component (K := K) (f := f) (i := i))

private theorem guard_scheduled : GuardsShape (code (K := K) (f := f) (i := i)) (shape D) := by
  let P : Grid n (ProtocolGrid.rootPred F n+1) → ∀ {H input r₁ r₂ s r}, TreeCode H input r₁ r₂ s r → Prop :=
    fun θ _ _ _ _ _ _ T => GuardsShape T (ThresholdParameters.tree (d n) θ (normal D) (Nat.zero_lt_succ _))
  exact ProtocolGrid.threshold_induction K f n (normal D) (component (K := K) (f := f) (i := i))
    (repetition (K := K) (f := f) (i := i)) P (fun θ => guard_normal (f n) (normal D) (K.target n) ToeplitzMask.bitHash θ)

/-- A checked native branch-two basis opening uses both public shape
checks, on the fixed threshold and repetition of the actual transcript. -/
theorem checked_shape {b : Bool} {word : Message} (O : D.Checked b word) :
    (shape D).validFirst (FirstTree.ofTree O.tree) = true ∧ (shape D).validSecond O.tree = true := by
  let S := (A (K := K) (f := f)).setup n
  let T := code (K := K) (f := f) (i := i)
  have decoded := S.decoded_branch2 T O.decoded
  obtain ⟨f',first,projection⟩ := decoded.1
  have firstWire := (S.recordedFirst_fields T first).choose_spec.2.2.1
  have secondWire := decoded.2.1
  refine ⟨(guard_scheduled D).1 _ ?_,(guard_scheduled D).2 _ ?_⟩
  · rw [← projection,firstWire]
    simp [CopySetup.firstPart]
  · rw [secondWire]
    simp [CopySetup.secondPart]

include D in
private theorem image_native : ((A (K := K) (f := f)).primitives n).image = image (f n) := by
  let P : Grid n (ProtocolGrid.rootPred F n+1) → ∀ {H input r₁ r₂ s r}, TreeCode H input r₁ r₂ s r → Prop :=
    fun _ H _ _ _ _ _ _ => H.image = image (f n)
  exact ProtocolGrid.threshold_induction K f n (normal D) (component (K := K) (f := f) (i := i))
    (repetition (K := K) (f := f) (i := i)) P (fun _ => rfl)

private theorem source_width : Shape.widthLaw false (inputWidth n (d n)) (shape D) := by
  let θ := ProtocolGrid.thresholdAt K f n (normal D) (component (K := K) (f := f) (i := i))
  change Shape.widthLaw false (inputWidth n (d n)) (ThresholdParameters.tree (d n) θ (normal D) (Nat.zero_lt_succ _))
  apply thresholdTree_widthLaw
  · rfl
  · intro j _
    exact congrArg (fun z : ℕ × ℕ => 7 * z.1) (width_output (d := d n) θ (normal D) j).symm
  · change (ProtocolGrid.rootPred F n+1)*k n =
      (ProtocolGrid.rootPred F n+1) * ((widths (d n) θ (normal D) (depth n)).1.outputWidth)
    rw [← final_output n]
    exact congrArg (fun z : ℕ × ℕ => (ProtocolGrid.rootPred F n+1)*z.1)
      (width_output (d := d n) θ (normal D) (depth n)).symm

private theorem unpackImage {n d : ℕ} (f : Bits n → Bits d) {x y : Message}
    (found : image f x = y) (nonempty : y ≠ []) :
    ∃ source : Bits n, x = pad (inputWidth n d) source ∧ y = pad (inputWidth n d) (f source) := by
  unfold image at found
  split at found
  · rename_i source _
    split at found
    · rename_i encoded
      exact ⟨source,encoded.symm,found.symm⟩
    · exact False.elim (nonempty found.symm)
  · exact False.elim (nonempty found.symm)

/-- A checked reflected leaf is a genuine padded preimage for the function
at this length. The image is at the same path of the recorded first tree. -/
theorem checked_source_preimage (positive : 1 ≤ n) {b : Bool} {word : Message} (O : D.Checked b word)
    {path : List ℕ} {y x : Message} (leaf : SourceLeaf O.tree path y x) :
    (∃ source : Bits n, x = pad (inputWidth n (d n)) source ∧ y = pad (inputWidth n (d n)) (f n source)) ∧
      ∃ first, ((A (K := K) (f := f)).setup n).recordedFirst (code (K := K) (f := f) (i := i)) D.wire =
        some (O.σ,first) ∧ firstImageAt path ((code (K := K) (f := f) (i := i)).firstProof first) = some y := by
  let S := (A (K := K) (f := f)).setup n
  let T := code (K := K) (f := f) (i := i)
  have checked := S.decoded_branch2 T O.decoded
  have h := leaf.verifyImage checked.2.2.2.2.2.2
  rw [image_native D] at h
  have size := leaf.firstWidth (shape D) (inputWidth n (d n)) (source_width D) (checked_shape D O).1
  have nonempty : y ≠ [] := by
    intro empty
    have large : 1 ≤ inputWidth n (d n) := positive.trans (Nat.le_max_left _ _)
    simp [empty] at size
    omega
  refine ⟨unpackImage (f n) h nonempty,?_⟩
  obtain ⟨first,record,projection⟩ := checked.1
  exact ⟨first,record,projection ▸ leaf.firstImage⟩

variable (G : PhysicalReadout.Dilation test.dim) (positive : 1 ≤ n)

private abbrev nativeRead := ReadInstrument.terminal D G (UnlistedOpening.publicWord D positive)

private theorem raw_report {slot : Fin (nativeRead D G positive).size} {x : Bits (F.width n)}
    (read : (nativeRead D G positive).report slot = some x) :
    ∃ b : Bool, (Fintype.equivFin ReadInstrument.Path).symm slot = some (some (b,true)) ∧
      UnlistedOpening.publicWord D positive = some x := by
  dsimp only [nativeRead,ReadInstrument.terminal] at read
  cases path : (Fintype.equivFin ReadInstrument.Path).symm slot with
  | none => rw [path] at read; contradiction
  | some q =>
    cases q with
    | none => rw [path] at read; contradiction
    | some bc =>
      obtain ⟨b,c⟩ := bc
      cases c
      · rw [path] at read
        contradiction
      · rw [path] at read
        exact ⟨b,rfl,read⟩

/-- A nonzero entry of any raw-word output Kraus matrix uses the actual
input and reflected output witnesses, both on the same first opening. -/
theorem raw_checked {slot : Fin (nativeRead D G positive).size} {x : Bits (F.width n)}
    {j : Fin (Row.space G)} {k : Fin test.dim}
    (read : (nativeRead D G positive).report slot = some x)
    (amplitude : (nativeRead D G positive).kraus slot j k ≠ 0) :
    ∃ (b : Bool) (measured initial : Message) (O : D.Checked (!b) measured) (I : D.Checked b initial),
      (A (K := K) (f := f)).copies.copyWitness n (test.witness (Row.system G j)) i = some measured ∧
      (A (K := K) (f := f)).copies.copyWitness n (test.witness k) i = some initial ∧
      x = NativeTrialCoupling.castWord (ProtocolGrid.inputWidth K f n positive) O.σ ∧ O.σ = I.σ ∧
      F.targetHashGame.hash n (UnlistedOpening.key D) x = D.head.hash := by
  obtain ⟨b,path,word⟩ := raw_report D G positive read
  change ReadInstrument.terminalKraus D G ((Fintype.equivFin ReadInstrument.Path).symm slot) j k ≠ 0 at amplitude
  rw [path,ReadInstrument.terminalKraus_accept] at amplitude
  obtain ⟨measured,initial,O,I,measuredRead,initialRead,_,first⟩ := terminal_checked D G amplitude
  have same := Option.some.inj (word.symm.trans (UnlistedOpening.checked_word D positive O))
  exact ⟨b,measured,initial,O,I,measuredRead,initialRead,same,first,UnlistedOpening.public_hash D positive word⟩

/-- A nonzero output diagonal must come from at least one successful Kraus
entry at that output coordinate. No coarse word report is postselected. -/
theorem raw_output_entry (ρ : Operator test.dim) {x : Bits (F.width n)} {j : Fin (Row.space G)}
    (nonzero : (nativeRead D G positive).branch (some x) ρ j j ≠ 0) :
    ∃ (slot : Fin (nativeRead D G positive).size) (k : Fin test.dim),
      (nativeRead D G positive).report slot = some x ∧ (nativeRead D G positive).kraus slot j k ≠ 0 := by
  by_contra absent
  apply nonzero
  rw [ReadInstrument.Read.branch,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro slot _
  by_cases read : (nativeRead D G positive).report slot = some x
  · simp only [read,ite_true]
    have zero (k : Fin test.dim) : (nativeRead D G positive).kraus slot j k = 0 :=
      not_ne_iff.mp (fun h => absent ⟨slot,k,read,h⟩)
    simp [Matrix.mul_apply,zero]
  · simp [read]

/-- Every nonzero basis diagonal in the retained raw-word branch has a
checked reflected witness. Every one of its leaf paths carries a genuine
source preimage and the same image as the recorded first-phase opening. -/
theorem raw_output_sources (ρ : Operator test.dim) {x : Bits (F.width n)} {j : Fin (Row.space G)}
    (nonzero : (nativeRead D G positive).branch (some x) ρ j j ≠ 0) :
    ∃ (b : Bool) (measured : Message) (O : D.Checked (!b) measured),
      (A (K := K) (f := f)).copies.copyWitness n (test.witness (Row.system G j)) i = some measured ∧
      x = NativeTrialCoupling.castWord (ProtocolGrid.inputWidth K f n positive) O.σ ∧
      ∃ first, ((A (K := K) (f := f)).setup n).recordedFirst (code (K := K) (f := f) (i := i)) D.wire =
        some (O.σ,first) ∧
        ∀ path y preimage, SourceLeaf O.tree path y preimage →
          ∃ source : Bits n, preimage = pad (inputWidth n (d n)) source ∧
            y = pad (inputWidth n (d n)) (f n source) ∧
            firstImageAt path ((code (K := K) (f := f) (i := i)).firstProof first) = some y := by
  obtain ⟨slot,k,read,amplitude⟩ := raw_output_entry D G positive ρ nonzero
  obtain ⟨b,measured,initial,O,I,measuredRead,_,word,_,_⟩ := raw_checked D G positive read amplitude
  obtain ⟨first,known,projection⟩ := O.first D
  refine ⟨b,measured,O,measuredRead,word,first,known,?_⟩
  intro path y preimage leaf
  obtain ⟨⟨source,raw,image⟩,_⟩ := checked_source_preimage D positive O leaf
  exact ⟨source,raw,image,projection ▸ leaf.firstImage⟩

end Shape

end
end OwfCommit.TrialWitness
