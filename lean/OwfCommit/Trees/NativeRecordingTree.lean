import OwfCommit.Recording.RecorderArgument
import OwfCommit.Trees.NativeTreeOpening

/-! Assemble the recorder tree bounds from the serialized verifier and the
    prefix kernels on the recorder's actual stopped paths. -/
namespace OwfCommit.NativeRecordingTree

open HonestOpening TwoPhaseCommitment NativeTreeOpening RecorderArgument RecorderMarginals
open ClassicalInteraction RecorderInstrument RecordingCoverage CausalCandidateCount SecondPhaseRawCut
open Matrix
open scoped Classical ComplexOrder

noncomputable section

structure Family (M : Machines) where
  primitives : Primitives
  input : ℕ
  firstRounds : ℕ
  secondRounds : ℕ
  sender : ℕ
  receiver : ℕ
  setup : CopySetup primitives input
  code : Fin M.roots → TreeCode primitives input firstRounds secondRounds sender receiver
  index : Fin M.sites → Fin M.labels → ℕ
  image : Fin M.sites → Message → M.Image
  rootIndex : Bits (input+1) ≃ Fin (2^(input+1))

def Family.rootWord {M : Machines} (C : Family M) (d : Fin (2^(C.input+1))) : Message :=
  List.ofFn (C.rootIndex.symm d)

/-- Use the same per-threshold, per-repetition code as the serialized
    protocol, with the public root outcome selecting the actual copy. -/
def Family.ofSchedule {M : Machines} (S : Schedule) (n : ℕ)
    (copy : Fin M.roots → Fin (S.componentsPred n+1) × Fin (S.repetitionsPred n+1))
    (index : Fin M.sites → Fin M.labels → ℕ) (image : Fin M.sites → Message → M.Image)
    (rootIndex : Bits (S.inputPred n+1) ≃ Fin (2^(S.inputPred n+1))) : Family M where
  primitives := S.primitives n
  input := S.inputPred n
  firstRounds := S.firstRounds n
  secondRounds := S.secondRounds n
  sender := S.treeSender n
  receiver := S.treeReceiver n
  setup := S.setup n
  code ω := S.tree n (copy ω).1 (copy ω).2
  index := index
  image := image
  rootIndex := rootIndex

structure RawTerminal where
  transcript : Transcript
  bit : Bool
  answer : Message

structure Checked {M : Machines} (C : Family M) (ω : Fin M.roots) (t : Transcript) (b : Bool) (answer : Message) where
  key : Message
  hash : Message
  σ : Bits (C.input+1)
  firstIndex : Bits (C.input+1)
  secondIndex : Bits (C.input+1)
  firstMask : Bits (C.input+1)
  secondMask : Bits (C.input+1)
  tree : Tree
  verified : (C.setup.copyCode (C.code ω)).decode t answer =
    some (.branch2 b key σ firstIndex secondIndex firstMask secondMask hash tree)

/-- The initial acceptance projector reads only the bit and validity. The
    basis-word map is an analysis of its support, not a performed readout.
    The physical continuation may include reflection and the final fine
    block selector, with the reference included in the basis coordinates. -/
structure BeforeReflection {M : Machines} (C : Family M) (ω : Fin M.roots) (raw : RawTerminal) where
  inputs : ℕ
  branches : ℕ
  density : Operator inputs
  positive : density.PosSemidef
  openingWord : Fin inputs → Message
  accepted : Fin inputs → Bool
  legal : ∀ i, accepted i = true → Nonempty (Checked C ω raw.transcript (!raw.bit) (openingWord i))
  continuation : Fin branches → Matrix (Fin M.dim × Fin M.reference) (Fin inputs) ℂ

namespace BeforeReflection

variable {M : Machines} {C : Family M} {ω : Fin M.roots} {raw : RawTerminal}

def projector (R : BeforeReflection C ω raw) : Operator R.inputs :=
  Matrix.diagonal fun i => if R.accepted i then 1 else 0

def output (R : BeforeReflection C ω raw) : JointOperator M.dim M.reference :=
  ∑ a, let K := R.continuation a * R.projector; K * R.density * Kᴴ

def mass (R : BeforeReflection C ω raw) : ℝ := R.output.trace.re

theorem output_pos (R : BeforeReflection C ω raw) : R.output.PosSemidef := by
  unfold output
  exact Matrix.posSemidef_sum _ fun a _ => R.positive.mul_mul_conjTranspose_same _

/-- Positive mass after the reflection requires a basis word in the
    initial accepted bit-space. This proves existence without measuring it. -/
theorem opposite_support (R : BeforeReflection C ω raw) (positive : 0 < R.mass) :
    ∃ word, Nonempty (Checked C ω raw.transcript (!raw.bit) word) := by
  by_contra absent
  have rejected (i : Fin R.inputs) : R.accepted i = false := by
    cases h : R.accepted i
    · rfl
    · exact False.elim (absent ⟨R.openingWord i,R.legal i h⟩)
  have zero : R.projector = 0 := by simp [projector, rejected]
  simp [mass, output, zero] at positive

end BeforeReflection

private theorem observed_and_opposite {M : Machines} {C : Family M} {ω : Fin M.roots} {raw : RawTerminal}
    (observed : Checked C ω raw.transcript raw.bit raw.answer) {word : Message}
    (opposite : Checked C ω raw.transcript (!raw.bit) word) :
    ∃ zero one, Nonempty (Checked C ω raw.transcript false zero) ∧ Nonempty (Checked C ω raw.transcript true one) := by
  cases h : raw.bit
  · exact ⟨raw.answer,word,⟨by simpa only [h] using observed⟩,⟨by simpa only [h, Bool.not_false] using opposite⟩⟩
  · exact ⟨word,raw.answer,⟨by simpa only [h, Bool.not_true] using opposite⟩,⟨by simpa only [h] using observed⟩⟩

abbrev FrameAt (M : Machines) := Frame (Fin M.sites) (Fin M.labels)

variable {M : Machines} {E : Execution M} {W : ℕ} [NeZero W]

def terminalBlock (E : Execution M) (z : M.Path W) (j : Fin W) : JointOperator M.dim M.reference :=
  let c := z.1.2.1
  let pre := atPrefixRecord W j z.1.2.2.2
  ((E.plan c).lookaheadFine W (E.fine c)).branch
    ⟨z.1.2.2.1,j,pre.1,pre.2.1,z.2 j⟩ (E.Q.block z.1.1 c)

def terminalMass (E : Execution M) (z : M.Path W) (j : Fin W) : ℝ := (terminalBlock E z j).trace.re

/-- The public frame is selected before the second-phase challenge, and
    the measured witness coordinates read the actual terminal wires. -/
structure Terminal (C : Family M) (E : Execution M) (W : ℕ) [NeZero W] where
  frame : M.Control → Fin M.roots → FrameAt M
  raw : Fin M.roots → Option (Fin M.witnesses) → RawTerminal
  shape : ∀ c ω, (frame (M.control c) ω).shape = E.shape (M.control c) ω
  candidates : ∀ c ω, E.candidates (M.control c) ω =
    (frame (M.control c) ω).candidates C.primitives (Frame.Routed.savedBy C.index (M.leaves.saved c))
  measured : ∀ (z : M.Path W) (j : Fin W) (x : Fin M.witnesses),
    z.2 j = some x → 0 < terminalMass E z j →
    let ω := z.1.2.2.1
    let c := z.1.2.1
    let record := raw ω (z.2 j)
    ∃ (observed : Checked C ω record.transcript record.bit record.answer) (initial : BeforeReflection C ω record),
      initial.output = terminalBlock E z j ∧ M.wire (M.string x) = List.ofFn observed.σ ∧
      ∃ row, M.decode (ω,z.2 j) = some row ∧
        ∃ R : (frame (M.control c) ω).Routed (FirstTree.ofTree observed.tree) (M.string x),
          ∀ i a, (i,a) ∈ R.leaves → C.index i a = M.leaves.index row i

variable {C : Family M}

theorem Terminal.opening (D : Terminal C E W) (z : M.Path W) (j : Fin W) (a : Fin M.labels)
    (positive : 0 < terminalMass E z j) (output : M.forget (z.2 j) = some a) :
    ∃ u : OpenedTree (Fin M.sites) (Fin M.labels), u.value = a ∧ u.shape = E.tree z ∧
      u.valid ∧ u.marked (rootListed M.leaves M.decode z j) ∧ ∀ b, u.allows b ↔ b ∈ E.listAt z := by
  cases hz : z.2 j with
  | none => simp [Machines.forget, hz] at output
  | some x =>
    have hx : M.string x = a := by simpa [Machines.forget, hz] using output
    subst a
    obtain ⟨observed,_,_,_,row,decode,route,alignment⟩ := D.measured z j x hz positive
    obtain ⟨tree,hvalue,hshape,hvalid,hmarked,hallow⟩ := opening_of_decoded C.setup (C.code z.1.2.2.1)
      observed.verified route C.index (M.leaves.saved z.1.2.1) (M.leaves.index row) alignment
    refine ⟨tree,hvalue,hshape.trans (D.shape _ _),hvalid,?_,?_⟩
    · simpa [rootListed, LeafTest.listedSites, decode] using hmarked
    · simpa only [Execution.listAt, Execution.candidates', Function.comp_apply, D.candidates] using hallow

/-- Only the live classical records at a challenge boundary. In particular,
    the full virtual source tape, fine result and later root cycles do not
    appear in this view. -/
structure PrefixView (M : Machines) (cycles : ℕ) where
  source : M.Control
  root : Fin M.roots
  earlier : History (Fin M.values) (Fin M.labels) cycles
  estimate : Fin M.values
  wire : Transcript

private def Terminal.readPrefix (D : Terminal C E W) (z : M.Path W) (j : Fin W)
    (exchanges : ℕ) : PrefixView M j.val :=
  let prior := atPrefixRecord W j z.1.2.2.2
  ⟨M.control z.1.2.1,z.1.2.2.1,prior.1,prior.2.1,
    (D.raw z.1.2.2.1 (z.2 j)).transcript.take exchanges⟩

/-- The checked first opening and acknowledgment finish before the first
    second-phase challenge. -/
def Terminal.firstPrefix (D : Terminal C E W) (z : M.Path W) (j : Fin W) : PrefixView M j.val :=
  D.readPrefix z j (C.firstRounds+3)

/-- Read to the end of the child exchanges, before the parent IH begins. -/
def Terminal.beforeParent (D : Terminal C E W) (z : M.Path W) (j : Fin W)
    (childExchanges : ℕ) : PrefixView M j.val :=
  D.readPrefix z j (C.firstRounds+3+childExchanges)

private theorem recordedFirst_take {H : Primitives} {n r₁ r₂ sender receiver : ℕ}
    (S : CopySetup H n) (T : TreeCode H n r₁ r₂ sender receiver) (t : Transcript) :
    S.recordedFirst T (t.take (r₁+3)) = S.recordedFirst T t := by
  have drop : (t.take (r₁+3)).drop r₁ = (t.drop r₁).take 3 := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  have take : CopySetup.firstPart (r₁ := r₁) (t.take (r₁+3)) = CopySetup.firstPart (r₁ := r₁) t := by
    simp only [CopySetup.firstPart, List.take_take, Nat.min_eq_left (by omega : r₁ ≤ r₁+3)]
  unfold CopySetup.recordedFirst CopySetup.parseHeader
  simp only [drop]
  rcases t.drop r₁ with _ | ⟨⟨m,key⟩, _ | ⟨⟨digest,branch⟩, _ | ⟨⟨word,ack⟩,tail⟩⟩⟩
  · rfl
  · rfl
  · rcases branch with _ | ⟨b, _ | ⟨b',bs⟩⟩ <;> simp
  · rcases branch with _ | ⟨b, _ | ⟨b',bs⟩⟩ <;>
      rcases ack with _ | ⟨a, _ | ⟨a',as⟩⟩ <;> (try cases a) <;>
      simp [CopySetup.checkedFirst, take]

theorem Terminal.recordedFirst_firstPrefix (D : Terminal C E W) (z : M.Path W) (j : Fin W) :
    C.setup.recordedFirst (C.code z.1.2.2.1) (D.firstPrefix z j).wire =
      C.setup.recordedFirst (C.code z.1.2.2.1) (D.raw z.1.2.2.1 (z.2 j)).transcript :=
  recordedFirst_take _ _ _

private theorem accepted_terminal (z : M.Path W) (j : Fin W) (positive : 0 < E.weight z)
    (accept : rootTrial z j ≠ none) : ∃ x, z.2 j = some x ∧ 0 < terminalMass E z j := by
  obtain ⟨same,live⟩ := RecorderFirstOccurrence.decorated_terminal_support E.Q E.plan W E.fine M.forget E.refines z j positive
  cases hz : z.2 j with
  | none => exact False.elim (accept (by simpa [Machines.forget, hz] using same.symm))
  | some x => exact ⟨x,rfl,live⟩

/-- The first-opening prefix table records the true image and first private
    index at each source. Padded failures need no accepted metadata law. -/
structure Prefixes (D : Terminal C E W) where
  count : ℕ
  classify : (j : Fin W) → PrefixView M j.val → Fin count
  root : Fin W → Fin count → Fin M.roots
  first : Fin W → Fin count → FirstTree
  outside : Fin W → Fin count → ℕ
  node : Fin W → Fin count → Node (Fin M.labels)
  child : Fin W → Fin count → Fin (C.input+1) → FrameAt M
  imageWord : Fin W → Fin count → Fin M.sites → Message
  firstIndex : Fin W → Fin count → Fin M.sites → Fin M.indices
  images : ∀ j h i y,
    (i,y) ∈ (Frame.node (C.input+1) (outside j h) (node j h) (child j h)).firstImages (first j h) ↔
    y = imageWord j h i
  rootAligned : ∀ j z, 0 < E.weight z → root j (classify j (D.firstPrefix z j)) = z.1.2.2.1
  frameAligned : ∀ j z, 0 < E.weight z → rootTrial z j ≠ none →
    let h := classify j (D.firstPrefix z j)
    D.frame (M.control z.1.2.1) z.1.2.2.1 =
      .node (C.input+1) (outside j h) (node j h) (child j h)
  firstAligned : ∀ j z, 0 < E.weight z → rootTrial z j ≠ none →
    let view := D.firstPrefix z j
    ((C.setup.recordedFirst (C.code z.1.2.2.1) view.wire).map
      (fun data => (C.code z.1.2.2.1).firstProof data.2)) = some (first j (classify j view))
  sourceAligned : ∀ j z row, 0 < E.weight z → rootTrial z j ≠ none →
    M.decode (z.1.2.2.1,z.2 j) = some row → ∀ i,
      let h := classify j (D.firstPrefix z j)
      M.source.index i row = firstIndex j h i ∧ M.source.image i row = C.image i (imageWord j h i)

namespace Prefixes

variable {D : Terminal C E W} (P : Prefixes D)

def before (j : Fin W) (z : M.Path W) : Fin P.count := P.classify j (D.firstPrefix z j)

theorem before_congr (j : Fin W) {z z' : M.Path W} (same : D.firstPrefix z j = D.firstPrefix z' j) :
    P.before j z = P.before j z' := congrArg (P.classify j) same

def frame (j : Fin W) (h : Fin P.count) : FrameAt M :=
  .node (C.input+1) (P.outside j h) (P.node j h) (P.child j h)

def heavy (j : Fin W) (h : Fin P.count) : Finset (Fin M.sites) :=
  (P.frame j h).firstHeavy (P.first j h) (fun i y => C.image i y ∈ M.source.heavy i (P.firstIndex j h i))

theorem mem_heavy (j : Fin W) (h : Fin P.count) (i : Fin M.sites) :
    i ∈ P.heavy j h ↔ C.image i (P.imageWord j h i) ∈ M.source.heavy i (P.firstIndex j h i) := by
  simp only [heavy, Frame.firstHeavy, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a,y,⟨hy,hh⟩,eq⟩
    change a = i at eq
    subst a
    exact (P.images j h i y).mp hy ▸ hh
  · intro hmem
    exact ⟨i,P.imageWord j h i,⟨(P.images j h i _).mpr rfl,hmem⟩,rfl⟩

theorem prefixLaw (j : Fin W) (z : M.Path W) (positive : 0 < E.weight z) (accept : rootTrial z j ≠ none) :
    E.tree z = ThresholdTree.node (C.input+1) (P.outside j (P.before j z))
      (fun i => (P.child j (P.before j z) i).shape) ∧ rootHeavy M.leaves M.decode z j = P.heavy j (P.before j z) := by
  obtain ⟨x,hx,live⟩ := accepted_terminal z j positive accept
  obtain ⟨_,_,_,_,row,decoded,_,_⟩ := D.measured z j x hx live
  refine ⟨(D.shape _ _).symm.trans (congrArg Frame.shape (P.frameAligned j z positive accept)),?_⟩
  ext i
  obtain ⟨idx,img⟩ := P.sourceAligned j z row positive accept decoded i
  rw [P.mem_heavy]
  rw [rootHeavy, LeafTest.heavySites, decoded]
  change (i ∈ Finset.univ.filter (M.leaves.heavy row)) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change M.source.image i row ∈ M.source.heavy i (M.source.index i row) ↔ _
  rw [idx, img, before]

def conditional (j : Fin W) (h : Fin P.count) : M.Path W → ℝ := atPrefix E.weight (P.before j) h

def bad (j : Fin W) (h : Fin P.count) : Finset (Fin (C.input+1)) :=
  badPositions (fun i => (P.child j h i).shape) (P.heavy j h)

def hashWidth (k : ℕ) (j : Fin W) (h : Fin P.count) : ℕ :=
  ((C.input+1 - P.outside j h - 1)+1)*k + (C.input+1)*k/42

def wireSecond (D : Terminal C E W) (j : Fin W) (z : M.Path W) : Transcript :=
  CopySetup.secondPart (r₁ := C.firstRounds) (r₂ := C.secondRounds) (D.raw z.1.2.2.1 (z.2 j)).transcript

def fitsRoot (j : Fin W) (h : Fin P.count) (z : M.Path W) (t : Tree) : Prop :=
  (C.code (P.root j h)).secondWire t = wireSecond D j z

def outputs (j : Fin W) (h : Fin P.count) (z : M.Path W) : Finset (Fin (2^(C.input+1))) :=
  subtreeOutputs C.primitives (P.first j h) (P.fitsRoot j h z) C.rootWord

def bit (D : Terminal C E W) (j : Fin W) (z : M.Path W) (d : Fin (2^(C.input+1))) : Bool :=
  match CopySetup.recordedSecondMask (input := C.input) (r₁ := C.firstRounds) (r₂ := C.secondRounds)
      (D.raw z.1.2.2.1 (z.2 j)).transcript with
  | none => false
  | some mask => bitFromMask mask (C.rootIndex.symm d)

theorem reflected (j : Fin W) (z : M.Path W) (positive : 0 < E.weight z) (accept : rootTrial z j ≠ none) :
    ∃ a b, a ∈ P.outputs j (P.before j z) z ∧ b ∈ P.outputs j (P.before j z) z ∧
      bit D j z a = false ∧ bit D j z b = true := by
  obtain ⟨x,hx,live⟩ := accepted_terminal z j positive accept
  obtain ⟨observed,initial,physical,_⟩ := D.measured z j x hx live
  obtain ⟨word,⟨opposite⟩⟩ := initial.opposite_support (by rw [BeforeReflection.mass, physical]; exact live)
  obtain ⟨_,_,⟨zero⟩,⟨one⟩⟩ := observed_and_opposite observed opposite
  obtain ⟨proof,mask,first,maskCheck,zeroOut,oneOut,zeroBit,oneBit⟩ :=
    secondOutputs_reflected C.setup (C.code z.1.2.2.1) zero.verified one.verified
  have projected := P.firstAligned j z positive accept
  dsimp only at projected
  rw [D.recordedFirst_firstPrefix z j, first, Option.map_some, Option.some.injEq] at projected
  have mem (d : Bits (C.input+1)) (out : d ∈ secondOutputs (C.code z.1.2.2.1)
      ((C.code z.1.2.2.1).firstProof proof) (wireSecond D j z)) :
      C.rootIndex d ∈ P.outputs j (P.before j z) z := by
    obtain ⟨tree, hfirst, hwire, hd, verified⟩ := (Finset.mem_filter.mp out).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tree,hfirst.trans projected,
      by simpa only [fitsRoot, before, P.rootAligned j z positive] using hwire,
      by simpa only [Family.rootWord, Equiv.symm_apply_apply] using hd,verified⟩
  refine ⟨C.rootIndex zero.secondIndex,C.rootIndex one.secondIndex,mem _ zeroOut,mem _ oneOut,?_,?_⟩
  · simpa only [bit, maskCheck, Equiv.symm_apply_apply] using zeroBit
  · simpa only [bit, maskCheck, Equiv.symm_apply_apply] using oneBit

end Prefixes

variable {D : Terminal C E W} (P : Prefixes D)

/-- The external IH bounds are used on the pre-parent challenge kernel.
    Child supports are computed from the verified first child openings and
    their recorded second transcripts in chronological order. -/
structure Conditional (k : ℕ) (c : ℝ) (q : ℕ) (j : Fin W) (h : Fin P.count) where
  histories : ℕ
  childExchanges : ℕ
  parentRemains : childExchanges < C.secondRounds
  classifyIH : PrefixView M j.val → Fin histories
  seeds : ℕ
  seeds_pos : 0 < seeds
  depth : ℕ
  coord : RootCoordinates C.primitives (C.input+1) k (P.hashWidth k j h) seeds
  rootEncoding : coord.rootWord = C.rootWord
  childFirst : Fin (C.input+1) → FirstTree
  childWire : Fin (C.input+1) → Tree → Transcript
  recorded : Fin histories → Fin (C.input+1) → Transcript
  childSegments : ∀ z, 0 < P.conditional j h z →
    (Prefixes.wireSecond D j z).take childExchanges =
      (List.ofFn fun i => recorded (classifyIH (D.beforeParent z j childExchanges)) i).flatten
  order : InternalCandidateCount.ChildOrder (selectedChildSupport (v := P.outside j h) coord
    (P.bad j h) childFirst (fun x i t => childWire i t = recorded x i))
  childStart : Fin (C.input+1) → ℕ
  childOrder : Monotone childStart
  childBeforeParent : ∀ i, childStart i ≤ childExchanges
  classifyChild : Fin (C.input+1) → PrefixView M j.val → Fin order.histories
  childCausal : ∀ z, 0 < P.conditional j h z → ∀ i,
    order.before i (classifyIH (D.beforeParent z j childExchanges)) =
      classifyChild i (D.beforeParent z j (childStart i))
  below : ∀ i x, i ∈ firstBad (P.bad j h) (P.outside j h) →
    let beforeIH := fun z => classifyIH (D.beforeParent z j childExchanges)
    0 < prefixMass (prefixMass (P.conditional j h) beforeIH) (order.before i) x →
    BadTreeAt depth k (atPrefix (prefixMass (P.conditional j h) beforeIH) (order.before i) x)
      (fun y => selectedChildSupport (v := P.outside j h) coord (P.bad j h) childFirst
        (fun u i t => childWire i t = recorded u i) y i)
  parentWire : Transcript → Option Transcript
  lookup : M.Path W → Fin (2^(C.input+1)) → Fin seeds × Fin (2^(P.hashWidth k j h))
  routes : ∀ z, 0 < P.conditional j h z → ∀ d tree, FirstTree.ofTree tree = P.first j h → P.fitsRoot j h z tree →
    tree.secondIndex = coord.rootWord d →
    let beforeIH := classifyIH (D.beforeParent z j childExchanges)
    Nonempty {r : RoutedRoot coord tree childFirst (fun i t => childWire i t = recorded beforeIH i) (lookup z d) //
      parentWire ((Prefixes.wireSecond D j z).drop childExchanges) = some r.secondRecord.transcript}
  ihTwo : ∀ x (Γ : Finset (Fin seeds × Fin (2^(P.hashWidth k j h)))),
    (∑ z, if 2 ≤ (compatible (lookup z) Γ).card then
      atPrefix (P.conditional j h) (fun p => classifyIH (D.beforeParent p j childExchanges)) x z else 0) ≤
      c * (q : ℝ)^4 * Real.sqrt ((2 : ℝ)^(C.input+1) * density Γ)

namespace Conditional

variable {P} {k : ℕ} {c : ℝ} {q : ℕ} {j : Fin W} {h : Fin P.count}

def beforeIH (L : Conditional P k c q j h) (z : M.Path W) : Fin L.histories :=
  L.classifyIH (D.beforeParent z j L.childExchanges)

theorem beforeIH_congr (L : Conditional P k c q j h) {z z' : M.Path W}
    (same : D.beforeParent z j L.childExchanges = D.beforeParent z' j L.childExchanges) :
    L.beforeIH z = L.beforeIH z' := congrArg L.classifyIH same

theorem child_before_read (L : Conditional P k c q j h) (i : Fin (C.input+1)) (z : M.Path W)
    (positive : 0 < P.conditional j h z) :
    L.order.before i (L.beforeIH z) = L.classifyChild i (D.beforeParent z j (L.childStart i)) :=
  L.childCausal z positive i

def run (L : Conditional P k c q j h) (mass : 0 < prefixMass E.weight (P.before j) h)
    (bad : ¬ (ThresholdTree.node (C.input+1) (P.outside j h) (fun i => (P.child j h i).shape)).covers (P.heavy j h)) :
    {R : RootRun (C.input+1) k (C.input+1 - P.outside j h - 1) (P.hashWidth k j h) c q
      (P.conditional j h) (P.outputs j h) // R.free = Finset.univ \ firstBad (P.bad j h) (P.outside j h)} := by
  let R := rootRun_ofWire (atPrefix_nonneg E.weight_nonneg (P.before j) h)
    (atPrefix_total E.weight (P.before j) h mass).le L.beforeIH L.seeds_pos
    L.coord (P.first j h) (P.fitsRoot j h) (P.bad j h)
    (bad_card_of_not_covers _ _ bad) L.childFirst (fun x i t => L.childWire i t = L.recorded x i)
    L.order L.below L.lookup (fun z hz d t first wire index =>
      (L.routes z hz d t first wire index).map Subtype.val) L.ihTwo
  unfold Prefixes.outputs
  rw [← L.rootEncoding]
  exact R

end Conditional

/-- Only a positive prefix with a verified terminal opening and a bad
    first tree needs an IH continuation. -/
def CausalLaws (k : ℕ) (c : ℝ) (q : ℕ) : Prop :=
  ∀ j h, 0 < prefixMass E.weight (P.before j) h →
    (∃ z, 0 < P.conditional j h z ∧ rootTrial z j ≠ none) →
    ¬ (ThresholdTree.node (C.input+1) (P.outside j h) (fun i => (P.child j h i).shape)).covers (P.heavy j h) →
    Nonempty (Conditional P k c q j h)

def cut {k : ℕ} {c : ℝ} {q : ℕ} (laws : CausalLaws P k c q) :
    StoppedCut (C.input+1) k c q (E.weight (W := W)) rootTrial E.tree (rootHeavy M.leaves M.decode) :=
  StoppedCut.ofPrefix E.weight_nonneg (E.weight_total W).le P.before P.outside
    (fun j h i => (P.child j h i).shape) P.heavy P.prefixLaw P.outputs (fun j _ z => Prefixes.bit D j z)
    P.reflected (fun j h mass accept bad => by
      let R := (laws j h mass accept bad).some.run mass bad
      exact ⟨R.val,R.property⟩)

/-- Use the serialized verifier for the two tree estimates and retain the repair, sampling
and causal first-phase bounds. -/
def toBounds {s tol loss tau c : ℝ} {k q : ℕ}
    (B : Budgets E W s tol loss tau) (rootCount : InternalCandidateCount.TreeRootMixture E.rootWeight E.rootList)
    (laws : CausalLaws P k c q) (density_nonneg : 0 ≤ c)
    (cutBudget : rootRate (C.input+1) k c q ≤ tol / W) : Bounds E W s tol loss tau where
  toBudgets := B
  rootCount := rootCount
  arity := C.input+1
  width := k
  density := c
  slack := q
  density_nonneg := density_nonneg
  cut := cut P laws
  opening := D.opening
  cutBudget := cutBudget

/-- Inputs for the full tree part of one security length. The public
    threshold may select a different copy codec through `family.code`. -/
structure Realization (family : Family M) (E : Execution M) (W : ℕ) [NeZero W] (s tol loss tau : ℝ) where
  terminal : Terminal family E W
  prefixes : Prefixes terminal
  budget : Budgets E W s tol loss tau
  rootCount : InternalCandidateCount.TreeRootMixture E.rootWeight E.rootList
  width : ℕ
  density : ℝ
  slack : ℕ
  laws : CausalLaws prefixes width density slack
  density_nonneg : 0 ≤ density
  cutBudget : rootRate (family.input+1) width density slack ≤ tol / W

def Realization.bounds {s tol loss tau : ℝ} (R : Realization C E W s tol loss tau) : Bounds E W s tol loss tau :=
  toBounds R.prefixes R.budget R.rootCount R.laws R.density_nonneg R.cutBudget

end
end OwfCommit.NativeRecordingTree
