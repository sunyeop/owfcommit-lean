import OwfCommit.Commitment.TwoPhaseCommitment
import OwfCommit.Extraction.SecondPhaseRawCut

/-! The recursive opening and candidate relation on the same public node wires. -/
namespace OwfCommit.NativeTreeOpening

open HonestOpening RecordingCoverage TwoPhaseCommitment
open scoped Classical

noncomputable section

/-- Public data at one node. The word map is the private index encoding;
    at the root it includes undoing the public mask. -/
structure Node (A : Type) where
  transcript : Transcript
  hashLength : ℕ
  seedLength : ℕ
  word : A → Message

def Node.matches {A : Type} (N : Node A) (p : NodeRecord) (a : A) : Prop :=
  p.transcript = N.transcript ∧ p.hashLength = N.hashLength ∧
    p.seed.length = N.seedLength ∧ p.index = N.word a

def Node.accepts {A : Type} (N : Node A) (H : Primitives) (input : Message) (a : A) : Prop :=
  ∃ seed : Message, seed.length = N.seedLength ∧
    H.ihLabel N.transcript (N.word a) = seed ++ H.nodeHash N.hashLength seed input

theorem Node.accepts_of_matches {A : Type} {N : Node A} {H : Primitives}
    {p : NodeRecord} {a : A} {input : Message} (r : N.matches p a)
    (check : labelMatches H p input = true) : N.accepts H input a := by
  obtain ⟨transcript, hash, seed, index⟩ := r
  exact ⟨p.seed, seed, by simpa only [labelMatches, beq_iff_eq, transcript, hash, index] using check⟩

/-- When the primitives implement the triangular wire lookup, the node
    candidate equation is exactly the serialized IH verifier. -/
theorem Node.accepts_wire {A : Type} (N : Node A) (H : Primitives) {m k : ℕ}
    (wire : InteractiveHashing.PublicTranscript m k) (encode : A → Bits k)
    (transcript : N.transcript = InteractiveHashing.encodeFrom 0 wire)
    (indices : ∀ a, N.word a = List.ofFn (encode a))
    (interprets : ∀ a, H.ihLabel N.transcript (N.word a) =
      List.ofFn (InteractiveHashing.lookup wire (encode a))) (input : Message) (a : A) :
    N.accepts H input a ↔ ∃ seed : Message, seed.length = N.seedLength ∧
      InteractiveHashing.verifyWireLabel m k N.transcript (N.word a)
        (seed ++ H.nodeHash N.hashLength seed input) = true := by
  simp only [Node.accepts, interprets a]
  simp only [InteractiveHashing.verifyWireLabel, transcript, indices, InteractiveHashing.wireLookup_encode,
    beq_iff_eq, Option.some.injEq]

inductive Frame (ι A : Type) where
  | leaf (site : ι) (wire : Node A)
  | node (arity outside : ℕ) (wire : Node A) (child : Fin arity → Frame ι A)

namespace Frame

variable {ι A : Type}

def word : Frame ι A → A → Message
  | .leaf _ N | .node _ _ N _ => N.word

def shape : Frame ι A → ThresholdTree ι
  | .leaf i _ => .leaf i
  | .node m v _ child => .node m v fun i => (child i).shape

/-- The leaf images are read only from the checked first opening and
    the fixed layout of public source sites. -/
def firstImages : Frame ι A → FirstTree → Finset (ι × Message)
  | .leaf i _, .leaf _ y => {(i,y)}
  | .node m _ _ child, .parent _ n sub =>
    if h : m = n then Finset.univ.biUnion fun i : Fin m => (child i).firstImages (sub (Fin.cast h i)) else ∅
  | _, _ => ∅

def firstHeavy (F : Frame ι A) (first : FirstTree) (heavy : ι → Message → Prop) : Finset ι :=
  ((F.firstImages first).filter fun record => heavy record.1 record.2).image Prod.fst

def input {m : ℕ} (child : Fin m → Frame ι A) (tuple : Fin m → A) : Message :=
  (List.ofFn fun i => (child i).word (tuple i)).flatten

/-- Candidate propagation uses only saved source indices, the threshold
    profile, and the public IH transcripts. The disclosed opening is absent. -/
def candidates [Fintype A] (H : Primitives) (saved : ι → Finset A) : Frame ι A → Finset A
  | .leaf i _ => saved i
  | .node m v N child => Finset.univ.filter fun a => ∃ tuple : Fin m → A,
      N.accepts H (input child tuple) a ∧
      m ≤ (Finset.univ.filter fun i => tuple i ∈ (child i).candidates H saved).card + v

/-- The wire-layout facts read from the first opening at each node. The
    valid-label checks themselves are supplied by `FirstTree.verify`. -/
inductive Routed : (F : Frame ι A) → FirstTree → A → Type where
  | leaf {i N p y a} (align : N.matches p a) : Routed (.leaf i N) (.leaf p y) a
  | node {m v N child p sub a} (align : N.matches p a) (values : Fin m → A)
      (children : ∀ i, Routed (child i) (sub i) (values i)) :
      Routed (.node m v N child) (.parent p m sub) a

namespace Routed

variable {F : Frame ι A} {t : FirstTree} {a : A}

theorem word_eq (r : F.Routed t a) : F.word a = t.index := by
  cases r <;> exact ‹Node.matches _ _ _›.2.2.2.symm

def opened (H : Primitives) (saved : ι → Finset A) :
    {F : Frame ι A} → {t : FirstTree} → {a : A} → F.Routed t a → OpenedTree ι A
  | _, _, a, .leaf (i := i) _ => .leaf i a (saved i)
  | _, _, a, .node (m := m) (v := v) (N := N) (child := child) _ _ rs =>
    .node m v a (fun tuple z => N.accepts H (input child tuple) z)
      (fun i => opened H saved (rs i))

theorem opened_value (H : Primitives) (saved : ι → Finset A) (r : F.Routed t a) :
    (r.opened H saved).value = a := by
  cases r <;> rfl

theorem opened_shape (H : Primitives) (saved : ι → Finset A) (r : F.Routed t a) :
    (r.opened H saved).shape = F.shape := by
  induction r with
  | leaf => rfl
  | node _ _ _ ih =>
    simp only [opened, OpenedTree.shape, shape]
    exact congrArg (ThresholdTree.node _ _) (funext ih)

theorem opened_valid (H : Primitives) (saved : ι → Finset A) (r : F.Routed t a)
    (verify : t.verify H = true) : (r.opened H saved).valid := by
  induction r with
  | leaf => exact True.intro
  | node align values rs ih =>
    rename_i m v N child p sub a
    have checks : labelMatches H p ((List.ofFn fun i => (sub i).index).flatten) = true ∧
        ∀ i, (sub i).verify H = true := by simpa [FirstTree.verify] using verify
    obtain ⟨parent, checkChild⟩ := checks
    have inputs : input child values = (List.ofFn fun i => (sub i).index).flatten := by
      unfold input
      congr 1
      exact congrArg List.ofFn (funext fun i => word_eq (rs i))
    simp only [opened, OpenedTree.valid, opened_value, inputs]
    exact ⟨N.accepts_of_matches align parent, fun i => ih i (checkChild i)⟩

theorem opened_allows [Fintype A] (H : Primitives) (saved : ι → Finset A) (r : F.Routed t a) (b : A) :
    (r.opened H saved).allows b ↔ b ∈ F.candidates H saved := by
  induction r generalizing b with
  | leaf => rfl
  | node _ _ _ ih =>
    simp only [opened, OpenedTree.allows, candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [ih]

def leaves :
    {F : Frame ι A} → {t : FirstTree} → {a : A} → F.Routed t a → Finset (ι × A)
  | _, _, a, .leaf (i := i) _ => {(i,a)}
  | _, _, _, .node _ _ rs => Finset.univ.biUnion fun i => leaves (rs i)

theorem opened_marked (H : Primitives)
    (saved : ι → Finset A) (listed : Finset ι) (r : F.Routed t a)
    (marks : ∀ i a, (i,a) ∈ r.leaves → i ∈ listed → a ∈ saved i) : (r.opened H saved).marked listed := by
  induction r with
  | leaf => exact marks _ _ (Finset.mem_singleton_self _)
  | node _ _ _ ih =>
    intro i
    exact ih i (fun j b h => marks j b (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))

/-- Read each saved source index in the numbering used by the physical
    recorder at that source. -/
def savedBy [Fintype A] (index : ι → A → ℕ) (recorded : ι → Finset ℕ) (i : ι) : Finset A :=
  Finset.univ.filter fun a => index i a ∈ recorded i

theorem savedBy_card_le [Fintype A] (index : ι → A → ℕ) (recorded : ι → Finset ℕ) (i : ι)
    (injective : (↑(savedBy index recorded i) : Set A).InjOn (index i)) :
    (savedBy index recorded i).card ≤ (recorded i).card :=
  Finset.card_le_card_of_injOn (index i) (fun _ h => (Finset.mem_filter.mp h).2) injective

theorem opening [Fintype ι] [Fintype A] (H : Primitives) (index : ι → A → ℕ)
    (recorded : ι → Finset ℕ) (actual : ι → ℕ) (r : F.Routed t a)
    (verify : t.verify H = true)
    (aligned : ∀ i b, (i,b) ∈ r.leaves → index i b = actual i) :
    ∃ u : OpenedTree ι A,
      u.value = a ∧ u.shape = F.shape ∧ u.valid ∧
      u.marked (Finset.univ.filter fun i => actual i ∈ recorded i) ∧
      ∀ b, u.allows b ↔ b ∈ F.candidates H (savedBy index recorded) := by
  let saved := savedBy index recorded
  refine ⟨r.opened H saved, r.opened_value H saved, r.opened_shape H saved,
    r.opened_valid H saved verify, r.opened_marked H saved _ ?_, r.opened_allows H saved⟩
  intro i b hb hi
  simpa [saved, savedBy, aligned i b hb] using (Finset.mem_filter.mp hi).2

end Routed
end Frame

theorem verified_first {H : Primitives} {tree : Tree} (h : tree.verify H = true) :
    (FirstTree.ofTree tree).verify H = true := by
  induction tree with
  | leaf p q y x =>
    have checks : (labelMatches H p y = true ∧ labelMatches H q x = true) ∧ H.image x = y := by
      simpa [Tree.verify] using h
    exact checks.1.1
  | parent p q m child ih =>
    have checks : (labelMatches H p (childInput Tree.firstIndex child) = true ∧
      labelMatches H q (childInput Tree.secondIndex child) = true) ∧ ∀ i, (child i).verify H = true := by
      simpa [Tree.verify] using h
    simp [FirstTree.ofTree, FirstTree.verify, childInput] at checks ⊢
    exact ⟨checks.1.1, fun i => ih i (checks.2 i)⟩

theorem verified_leaf_image {H : Primitives} {p q : NodeRecord} {y x : Message}
    (verified : (Tree.leaf p q y x).verify H = true) :
    H.image x = y ∧ labelMatches H q x = true := by
  have checks : (labelMatches H p y = true ∧ labelMatches H q x = true) ∧ H.image x = y := by
    simpa [Tree.verify] using verified
  exact ⟨checks.2, checks.1.2⟩

theorem verified_second_parent {H : Primitives} {m : ℕ} {p q : NodeRecord} {children : Fin m → Tree}
    (verified : (Tree.parent p q m children).verify H = true) :
    H.ihLabel q.transcript q.index = q.seed ++ H.nodeHash q.hashLength q.seed (childInput Tree.secondIndex children) ∧
      ∀ i, (children i).verify H = true := by
  have fields : (labelMatches H p (childInput Tree.firstIndex children) = true ∧
      labelMatches H q (childInput Tree.secondIndex children) = true) ∧ ∀ i, (children i).verify H = true := by
    simpa [Tree.verify] using verified
  exact ⟨by simpa [labelMatches] using fields.1.2, fields.2⟩

/-- Enumerate the entire verified support of a public subtree. In a native
    layout `fitsWire` checks exactly the second-phase records of this subtree. -/
def subtreeOutputs {A : Type} [Fintype A] (H : Primitives) (first : FirstTree)
    (fitsWire : Tree → Prop) (encode : A → Message) : Finset A :=
  Finset.univ.filter fun a => ∃ tree : Tree, FirstTree.ofTree tree = first ∧ fitsWire tree ∧
    tree.secondIndex = encode a ∧ tree.verify H = true

/-- A checked second-phase parent supplies the tuple and hash equation used
    by `SecondPhaseRawCut.RootRun.ofPrefix`. The constrained child indices
    belong to the full verified supports of their actual subtree transcripts. -/
theorem checked_child_tuple {H : Primitives} {m k a seeds : ℕ} {p q : NodeRecord}
    {children : Fin m → Tree} (verified : (Tree.parent p q m children).verify H = true)
    (childFirst : Fin m → FirstTree) (fitsWire : Fin m → Tree → Prop)
    (encodeChild : Fin (2^k) → Message) (digits : Fin m → Fin (2^k))
    (childIndex : ∀ i, (children i).secondIndex = encodeChild (digits i))
    (childShape : ∀ i, FirstTree.ofTree (children i) = childFirst i)
    (childWire : ∀ i, fitsWire i (children i))
    (encodeSeed : Fin seeds → Message) (encodeHash : Fin (2^a) ↪ Message)
    (hash : Fin seeds → (Fin m → Fin (2^k)) → Fin (2^a))
    (hashWidth : q.hashLength = a) (seed : Fin seeds) (digest : Fin (2^a))
    (seedWidth : (encodeSeed seed).length = q.seed.length)
    (lookup : H.ihLabel q.transcript q.index = encodeSeed seed ++ encodeHash digest)
    (hashWire : ∀ s tuple, H.nodeHash a (encodeSeed s) ((List.ofFn fun i => encodeChild (tuple i)).flatten) =
      encodeHash (hash s tuple)) (selected : Finset (Fin m)) :
    ∃ tuple : Fin m → Fin (2^k),
      (∀ i ∈ selected, tuple i ∈ subtreeOutputs H (childFirst i) (fitsWire i) encodeChild) ∧
      digest = hash seed tuple := by
  obtain ⟨root, childrenVerified⟩ := verified_second_parent verified
  have inputs : childInput Tree.secondIndex children = (List.ofFn fun i => encodeChild (digits i)).flatten := by
    unfold childInput
    exact congrArg List.flatten (congrArg List.ofFn (funext childIndex))
  have label := lookup.symm.trans root
  have seedEq := List.append_inj_left label seedWidth
  have hashEq := List.append_inj_right label seedWidth
  rw [← seedEq, hashWidth, inputs, hashWire] at hashEq
  refine ⟨digits, fun i _ => ?_, encodeHash.injective hashEq⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, children i, childShape i, childWire i,
    childIndex i, childrenVerified i⟩

theorem unmask_first {n : ℕ} {d σ mask : Bits n} (verified : maskString d σ = mask) :
    maskString mask σ = d := by
  funext i
  have h := congrFun verified i
  cases hd : d i <;> cases hs : σ i <;> simp_all [maskString]

section Serialized

variable {H : Primitives} {input r₁ r₂ sender receiver : ℕ}
variable (S : CopySetup H input) (T : TreeCode H input r₁ r₂ sender receiver)

theorem opening_of_recordedFirst {ι A : Type} [Fintype ι] [Fintype A]
    {t : Transcript} {σ : Bits (input + 1)} {f : T.First} {F : Frame ι A} {a : A}
    (accepted : S.recordedFirst T t = some (σ,f)) (route : F.Routed (T.firstProof f) a)
    (index : ι → A → ℕ) (recorded : ι → Finset ℕ) (actual : ι → ℕ)
    (aligned : ∀ i z, (i,z) ∈ route.leaves → index i z = actual i) :
    ∃ u : OpenedTree ι A, u.value = a ∧ u.shape = F.shape ∧ u.valid ∧
      u.marked (Finset.univ.filter fun i => actual i ∈ recorded i) ∧
      ∀ z, u.allows z ↔ z ∈ F.candidates H (Frame.Routed.savedBy index recorded) := by
  obtain ⟨_,_,_,_,verified,_,_,_⟩ := S.recordedFirst_fields T accepted
  exact route.opening H index recorded actual verified aligned

/-- The actual branch-2 wire decoder supplies a first-phase opening usable
    by the recorder. Only layout and index numbering are supplied locally. -/
theorem opening_of_decoded {ι A : Type} [Fintype ι] [Fintype A]
    {t : Transcript} {w key digest : Message} {b : Bool} {σ d₁ d₂ p₁ p₂ : Bits (input + 1)}
    {tree : Tree} {F : Frame ι A} {a : A}
    (accepted : (S.copyCode T).decode t w = some (.branch2 b key σ d₁ d₂ p₁ p₂ digest tree))
    (route : F.Routed (FirstTree.ofTree tree) a)
    (index : ι → A → ℕ) (recorded : ι → Finset ℕ) (actual : ι → ℕ)
    (aligned : ∀ i z, (i,z) ∈ route.leaves → index i z = actual i) :
    ∃ u : OpenedTree ι A, u.value = a ∧ u.shape = F.shape ∧ u.valid ∧
      u.marked (Finset.univ.filter fun i => actual i ∈ recorded i) ∧
      ∀ z, u.allows z ↔ z ∈ F.candidates H (Frame.Routed.savedBy index recorded) := by
  obtain ⟨_,_,_,_,_,_,verified⟩ := S.decoded_branch2 T accepted
  exact route.opening H index recorded actual (verified_first verified) aligned

/-- Full support of verified second outputs for fixed first opening and
    second wire. It ranges over all witnesses, independent of what an
    adversary reveals or of the bit mask used after the IH challenges. -/
def secondOutputs (first : FirstTree) (wire : Transcript) : Finset (Bits (input + 1)) :=
  subtreeOutputs H first (fun tree => T.secondWire tree = wire) List.ofFn

theorem secondOutputs_of_decoded {t : Transcript} {w key digest : Message} {b : Bool}
    {σ d₁ d₂ p₁ p₂ : Bits (input + 1)} {tree : Tree}
    (accepted : (S.copyCode T).decode t w = some (.branch2 b key σ d₁ d₂ p₁ p₂ digest tree)) :
    ∃ f, S.recordedFirst T t = some (σ,f) ∧
      d₂ ∈ secondOutputs T (T.firstProof f) (CopySetup.secondPart (r₁ := r₁) (r₂ := r₂) t) ∧
      CopySetup.recordedSecondMask (input := input) (r₁ := r₁) (r₂ := r₂) t = some p₂ ∧
      maskBit d₂ b = p₂ := by
  obtain ⟨⟨f,first,eq⟩,wire,_,index,mask,hMask,verified⟩ := S.decoded_branch2 T accepted
  exact ⟨f, first, (Finset.mem_filter.mpr ⟨Finset.mem_univ _, tree, eq.symm, wire, index, verified⟩), mask, hMask⟩

/-- Both final branch-2 witnesses disclose the same first input and first
    tree. In particular their first-image heavy set was fixed at commit. -/
theorem sameFirst_of_decoded {t : Transcript} {w w' key key' digest digest' : Message} {b b' : Bool}
    {σ σ' d₁ d₁' d₂ d₂' p₁ p₁' p₂ p₂' : Bits (input + 1)} {tree tree' : Tree}
    (one : (S.copyCode T).decode t w = some (.branch2 b key σ d₁ d₂ p₁ p₂ digest tree))
    (two : (S.copyCode T).decode t w' = some (.branch2 b' key' σ' d₁' d₂' p₁' p₂' digest' tree')) :
    σ = σ' ∧ FirstTree.ofTree tree = FirstTree.ofTree tree' := by
  obtain ⟨⟨f,fst,proj⟩,_⟩ := S.decoded_branch2 T one
  obtain ⟨⟨f',fst',proj'⟩,_⟩ := S.decoded_branch2 T two
  have eq := Option.some.inj (fst.symm.trans fst')
  have proofEq := congrArg Prod.snd eq
  exact ⟨congrArg Prod.fst eq, proj.symm.trans ((congrArg T.firstProof proofEq).trans proj')⟩

/-- Two accepted opposite bits on the same actual transcript yield two
    distinct verified second supports for the one recorded first opening. -/
theorem secondOutputs_of_opposite {t : Transcript} {w₀ w₁ key₀ key₁ digest₀ digest₁ : Message}
    {σ₀ σ₁ d₀₁ d₁₁ d₀ d₁ p₀₁ p₁₁ p₀ p₁ : Bits (input + 1)} {tree₀ tree₁ : Tree}
    (zero : (S.copyCode T).decode t w₀ = some (.branch2 false key₀ σ₀ d₀₁ d₀ p₀₁ p₀ digest₀ tree₀))
    (one : (S.copyCode T).decode t w₁ = some (.branch2 true key₁ σ₁ d₁₁ d₁ p₁₁ p₁ digest₁ tree₁)) :
    ∃ f, S.recordedFirst T t = some (σ₀,f) ∧
      let out := secondOutputs T (T.firstProof f) (CopySetup.secondPart (r₁ := r₁) (r₂ := r₂) t)
      d₀ ∈ out ∧ d₁ ∈ out ∧ d₀ ≠ d₁ := by
  obtain ⟨f₀,first₀,h₀,wire₀,mask₀⟩ := secondOutputs_of_decoded S T zero
  obtain ⟨f₁,first₁,h₁,wire₁,mask₁⟩ := secondOutputs_of_decoded S T one
  have proofEq : f₀ = f₁ := congrArg Prod.snd (Option.some.inj (first₀.symm.trans first₁))
  have equalMask : maskBit d₀ false = maskBit d₁ true :=
    mask₀.trans ((Option.some.inj (wire₀.symm.trans wire₁)).trans mask₁.symm)
  refine ⟨f₀,first₀,h₀,proofEq.symm ▸ h₁,?_⟩
  intro h
  have impossible := congrFun equalMask (0 : Fin (input + 1))
  rw [h] at impossible
  cases value : d₁ 0 <;> simp [maskBit, value] at impossible

def bitFromMask {m : ℕ} (mask d : Bits (m + 1)) : Bool := xor (d 0) (mask 0)

theorem bitFromMask_of_checked {m : ℕ} {mask d : Bits (m + 1)} {b : Bool}
    (check : maskBit d b = mask) : bitFromMask mask d = b := by
  have atZero := congrFun check 0
  unfold bitFromMask
  rw [← atZero]
  cases hd : d 0 <;> cases b <;> simp [maskBit, hd]

/-- The actual public mask decodes the two support indices to opposite
    bits, which supplies `StoppedCut.ofPrefix`'s reflected event witness. -/
theorem secondOutputs_reflected {t : Transcript} {w₀ w₁ key₀ key₁ digest₀ digest₁ : Message}
    {σ₀ σ₁ d₀₁ d₁₁ d₀ d₁ p₀₁ p₁₁ p₀ p₁ : Bits (input + 1)} {tree₀ tree₁ : Tree}
    (zero : (S.copyCode T).decode t w₀ = some (.branch2 false key₀ σ₀ d₀₁ d₀ p₀₁ p₀ digest₀ tree₀))
    (one : (S.copyCode T).decode t w₁ = some (.branch2 true key₁ σ₁ d₁₁ d₁ p₁₁ p₁ digest₁ tree₁)) :
    ∃ f mask, S.recordedFirst T t = some (σ₀,f) ∧
      CopySetup.recordedSecondMask (input := input) (r₁ := r₁) (r₂ := r₂) t = some mask ∧
      let out := secondOutputs T (T.firstProof f) (CopySetup.secondPart (r₁ := r₁) (r₂ := r₂) t)
      d₀ ∈ out ∧ d₁ ∈ out ∧ bitFromMask mask d₀ = false ∧ bitFromMask mask d₁ = true := by
  obtain ⟨f,first,h₀,h₁,_⟩ := secondOutputs_of_opposite S T zero one
  obtain ⟨_,_,_,wire₀,check₀⟩ := secondOutputs_of_decoded S T zero
  obtain ⟨_,_,_,wire₁,check₁⟩ := secondOutputs_of_decoded S T one
  have maskEq := Option.some.inj (wire₀.symm.trans wire₁)
  exact ⟨f,p₀,first,wire₀,h₀,h₁,bitFromMask_of_checked check₀,bitFromMask_of_checked (check₁.trans maskEq.symm)⟩

end Serialized

section RawCut

open CausalCandidateCount SecondPhaseRawCut

structure RootCoordinates (H : Primitives) (m k a seeds : ℕ) where
  rootWord : Fin (2^m) → Message
  childWord : Fin (2^k) → Message
  seedWord : Fin seeds → Message
  digestWord : Fin (2^a) ↪ Message
  hash : Fin seeds → (Fin m → Fin (2^k)) → Fin (2^a)
  hashWire : ∀ s tuple, H.nodeHash a (seedWord s) ((List.ofFn fun i => childWord (tuple i)).flatten) =
    digestWord (hash s tuple)

/-- The parsed coordinates of a second-phase root and its child transcripts.
    There is no assumption of a valid root label or a supported child output. -/
structure RoutedRoot {H : Primitives} {m k a seeds : ℕ}
    (C : RootCoordinates H m k a seeds) (tree : Tree) (childFirst : Fin m → FirstTree)
    (fitsChild : Fin m → Tree → Prop) (label : Fin seeds × Fin (2^a)) where
  firstRecord : NodeRecord
  secondRecord : NodeRecord
  children : Fin m → Tree
  root : tree = Tree.parent firstRecord secondRecord m children
  digits : Fin m → Fin (2^k)
  childIndex : ∀ i, (children i).secondIndex = C.childWord (digits i)
  childOpening : ∀ i, FirstTree.ofTree (children i) = childFirst i
  childWire : ∀ i, fitsChild i (children i)
  hashWidth : secondRecord.hashLength = a
  seedWidth : (C.seedWord label.1).length = secondRecord.seed.length
  lookup : H.ihLabel secondRecord.transcript secondRecord.index = C.seedWord label.1 ++ C.digestWord label.2

def selectedChildSupport {H : Primitives} {m k a seeds histories v : ℕ}
    (C : RootCoordinates H m k a seeds) (bad : Finset (Fin m))
    (childFirst : Fin m → FirstTree) (fitsChild : Fin histories → Fin m → Tree → Prop)
    (h : Fin histories) (i : Fin m) : Finset (Fin (2^k)) :=
  if i ∈ firstBad bad v then subtreeOutputs H (childFirst i) (fitsChild h i) C.childWord else ∅

/-- Use the actual full root and child wire supports in the conditional IH
    argument. The external IH estimates refer to the chronological prefix
    kernel. Valid root tuples and selected child memberships follow from
    the recursive verifier, before applying those estimates. -/
def rootRun_ofWire {Ω : Type} [Fintype Ω] {H : Primitives}
    {histories m k a v seeds depth q : ℕ} {c : ℝ} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω ≤ 1) (before : Ω → Fin histories) (hs : 0 < seeds)
    (C : RootCoordinates H m k a seeds) (first : FirstTree) (fitsRoot : Ω → Tree → Prop)
    (bad : Finset (Fin m)) (hbad : v+1 ≤ bad.card)
    (childFirst : Fin m → FirstTree) (fitsChild : Fin histories → Fin m → Tree → Prop)
    (order : InternalCandidateCount.ChildOrder (selectedChildSupport (v := v) C bad childFirst fitsChild))
    (below : ∀ i h, i ∈ firstBad bad v →
      0 < prefixMass (prefixMass p before) (order.before i) h →
      BadTreeAt depth k (atPrefix (prefixMass p before) (order.before i) h)
        (fun x => selectedChildSupport (v := v) C bad childFirst fitsChild x i))
    (lookup : Ω → Fin (2^m) → Fin seeds × Fin (2^a))
    (routes : ∀ ω, 0 < p ω → ∀ z tree, FirstTree.ofTree tree = first → fitsRoot ω tree →
      tree.secondIndex = C.rootWord z →
      Nonempty (RoutedRoot C tree childFirst (fitsChild (before ω)) (lookup ω z)))
    (ihTwo : ∀ h (Γ : Finset (Fin seeds × Fin (2^a))),
      (∑ ω, if 2 ≤ (CausalCandidateCount.compatible (lookup ω) Γ).card then atPrefix p before h ω else 0) ≤
        c * (q : ℝ)^4 * Real.sqrt ((2 : ℝ)^m * density Γ)) :
    {R : RootRun m k (m-v-1) a c q p (fun ω => subtreeOutputs H first (fitsRoot ω) C.rootWord) //
      R.free = Finset.univ \ firstBad bad v} := by
  refine ⟨RootRun.ofPrefix hp ht before hs C.hash (selectedChildSupport (v := v) C bad childFirst fitsChild)
    order bad hbad (fun h i hi => by simp [selectedChildSupport, hi]) below lookup ?_ ihTwo, rfl⟩
  intro ω hω z hz
  obtain ⟨tree, opening, trace, index, verified⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨r⟩ := routes ω hω z tree opening trace index
  have check : (Tree.parent r.firstRecord r.secondRecord m r.children).verify H = true := r.root ▸ verified
  obtain ⟨digits, support, hash⟩ := checked_child_tuple check childFirst (fitsChild (before ω))
    C.childWord r.digits r.childIndex r.childOpening r.childWire C.seedWord C.digestWord C.hash
    r.hashWidth (lookup ω z).1 (lookup ω z).2 r.seedWidth r.lookup C.hashWire (firstBad bad v)
  exact ⟨digits, fun i hi => by simpa [selectedChildSupport, hi] using support i hi, hash⟩

end RawCut

end
end OwfCommit.NativeTreeOpening
