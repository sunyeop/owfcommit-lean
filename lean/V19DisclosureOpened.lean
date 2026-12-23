import V19MeasuredSuffix
import V19ResidualPrior

/-! Decode the first packet emitted by a supported selected disclosure. -/
namespace OwfCommit.V19DisclosureOpened

open ClassicalInteraction InteractiveHashing NativeHonestTree TwoPhaseCommitment TwoPhaseReplay
open V19Parameters V19NativeDisclosures V19EarlyDisclosure V19OpeningLikelihood
open HonestOpening (maskString)
open scoped Classical

noncomputable section

section Packet

variable {H : HonestOpening.Primitives} {input r₁ r₂ sender receiver : ℕ}
  (S : CopySetup H input) (T : TreeCode H input r₁ r₂ sender receiver)

private theorem checked_packet {t : Transcript} {head : CopySetup.Header input S.keyWidth}
    {σ recorded : Bits (input+1)} {w : Message} {o : T.First}
    (accepted : S.checkedFirst T t head (List.ofFn σ ++ w) = some (recorded,o)) :
    recorded = σ ∧ T.firstDecode w = some o := by
  have take : GraphWire.takeExact (input+1) (List.ofFn σ ++ w) = some (List.ofFn σ,w) := by
    simpa only [List.length_ofFn] using GraphWire.takeExact_append (List.ofFn σ) w
  cases decoded : T.firstDecode w with
  | none => simp [-List.ofFn_succ, CopySetup.checkedFirst, take, decoded] at accepted
  | some proof =>
    simp [-List.ofFn_succ, CopySetup.checkedFirst, take, decoded] at accepted
    exact ⟨accepted.2.1.symm, congrArg some accepted.2.2⟩

private theorem recorded_packet {t : Transcript} {ack : Message}
    {σ recorded : Bits (input+1)} {w : Message} {o : T.First}
    (tail : (t.drop r₁).drop 2 = [(List.ofFn σ ++ w,ack)])
    (accepted : S.recordedFirst T t = some (recorded,o)) : recorded = σ ∧ T.firstDecode w = some o := by
  cases parsed : S.parseHeader (r₁ := r₁) t with
  | none => simp [CopySetup.recordedFirst, parsed] at accepted
  | some head =>
    cases branch : head.second
    · simp [CopySetup.recordedFirst, parsed, branch] at accepted
    · cases ack with
      | nil => simp [CopySetup.recordedFirst, parsed, tail] at accepted
      | cons b rest =>
        cases rest with
        | nil =>
          cases b
          · simp [CopySetup.recordedFirst, parsed, tail] at accepted
          · apply checked_packet S T (t := t) (head := head)
            simpa [CopySetup.recordedFirst, parsed, branch, tail] using accepted
        | cons next rest => simp [CopySetup.recordedFirst, parsed, tail] at accepted

end Packet

section Selected

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily D)
  {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages)

private abbrev R := (V19Grid.schedule K f).firstRounds n

/-- The original first-phase wire used when forming the disclosed packet. -/
def firstWire (tree : NativeHonestTree.Tree) (a : Early K f (n := n) (messages := messages)) : Transcript :=
  (weightedPrefix Q (send tree.firstOrder) (R K f (n := n)) [] a.1).1

/-- Positive-mass recorded data come from the exact encoded first opening
in the offered packet, with its original completed first-phase log. -/
theorem opening_at_early (tree : NativeHonestTree.Tree) (σ pad₁ : Bits (N K f (n := n)))
    (a : Early K f (n := n) (messages := messages)) (prior : Transcript)
    (same : (earlyOnTree K f h A Q tree σ pad₁ a).1 = prior)
    (nonzero : (earlyOnTree K f h A Q tree σ pad₁ a).2 ≠ 0) :
    ∃ (r : (T K f h A).First) (log : List Done),
      (S K f).recordedFirst (T K f h A) prior = some (σ,r) ∧
      completion tree.firstOrder (firstWire K f Q tree a) = some log ∧
      firstOpeningOnTree log tree = some ((T K f h A).firstProof r) := by
  let first := weightedPrefix Q (send tree.firstOrder) (R K f (n := n)) [] a.1
  let key := a.2.1
  let br := a.2.2.1
  let ack := a.2.2.2
  let index := ((tree.completedRoot tree.firstOrder first.1).bind (fun r => decodeBits _ r.index)).getD pad₁
  let mask := List.ofFn (maskString index σ)
  let digest := hashWire (S K f) σ key.val
  let word := (((completion tree.firstOrder first.1).bind (fun log => firstOpeningOnTree log tree)).map
    TreeOpeningCodec.firstEncode).getD []
  have offered : (offeredOnTree K f Q tree σ pad₁ a).1 = prior := same
  have existsOpen : ((S K f).recordedFirst (T K f h A) prior).isSome := by
    by_contra absent
    exact nonzero (by simp [earlyOnTree, offered, absent])
  obtain ⟨⟨recorded,r⟩,accepted⟩ := Option.isSome_iff_exists.mp existsOpen
  have firstNonzero : first.2 ≠ 0 := by
    intro zero
    apply nonzero
    dsimp [first] at zero
    simp [earlyOnTree, offeredOnTree, zero]
  have len : first.1.length = R K f (n := n) := by
    obtain ⟨v,physical,_,mass⟩ := weightedPrefix_suffix Q (send tree.firstOrder) (R K f (n := n)) [] a.1
    change first.1 = [] ++ v at physical
    change first.2 = _ at mass
    split at mass
    next full => simpa [physical] using full
    next => exact (firstNonzero mass).elim
  have envelope : prior = first.1 ++ [(mask,key.val),(digest,br.val),(List.ofFn σ ++ word,ack.val)] := by
    rw [← offered]
    simp only [offeredOnTree, first, key, br, ack, mask, index, digest, word,
      List.append_assoc, List.cons_append, List.nil_append]
  have tail : (prior.drop (R K f (n := n))).drop 2 = [(List.ofFn σ ++ word,ack.val)] := by
    rw [← len, envelope, List.drop_left]
    rfl
  obtain ⟨rfl,decoded⟩ := recorded_packet (S K f) (T K f h A) tail accepted
  have proof : TreeOpeningCodec.firstDecode word = some ((T K f h A).firstProof r) := by
    rw [← V19SelectedOpening.selected_firstDecode K f h A word, decoded]
    rfl
  cases completed : completion tree.firstOrder first.1 with
  | none => simp [word, completed, TreeOpeningCodec.firstDecode, TreeOpeningCodec.readFirst, TreeOpeningCodec.finish] at proof
  | some log =>
    cases native : firstOpeningOnTree log tree with
    | none => simp [word, completed, native, TreeOpeningCodec.firstDecode, TreeOpeningCodec.readFirst,
        TreeOpeningCodec.finish] at proof
    | some actual =>
      have agree : actual = (T K f h A).firstProof r := by
        simpa [word, completed, native] using proof
      exact ⟨r,log,accepted,completed,native.trans (congrArg some agree)⟩

private abbrev shape := selectedShape K f h A
private abbrev prim := NativeTreeProtocol.primitives (image (f n)) (K.target n) V19Mask.bitHash

/-- Every supported residual for a disclosure emits the same recorded
first proof and passes the actual native second-phase gate. -/
theorem readAt_of_recorded {prior : Transcript} {σ : Bits (N K f (n := n))} {r : (T K f h A).First}
    (recorded : (S K f).recordedFirst (T K f h A) prior = some (σ,r))
    (p : Disclosure (D n) (shape K f h A)) (log : List Done)
    (generated : firstOpeningOnTree log (firstFromDisclosure (imageCode (D := D) (n := n)) (shape K f h A) p) =
      some ((T K f h A).firstProof r)) (hp : p ∈ (publicLaw (f n) _).support)
    (x : Residual n (shape K f h A)) (hx : x ∈ (residualLaw (f n) _ p).support) :
    let t := assemble (sourceCode (D := D) (n := n)) (shape K f h A) p x
    ((T K f h A).firstProof r).verify (prim K f (n := n)) = true ∧
      t.imagesMatch (image (f n)) ((T K f h A).firstProof r) = true ∧
      ∀ wire, V19MeasuredSuffix.readAt K f h A prior wire t =
        V19NativeParentRead.nativeIndex t.secondTree (N K f (n := n)) t.secondTree.postorder wire := by
  dsimp only
  let t := assemble (sourceCode (D := D) (n := n)) (shape K f h A) p x
  have emits : t.firstOpening (image (f n)) log = some ((T K f h A).firstProof r) :=
    (firstOpening_assemble (f n) _ _ _ (image_pad (f n)) _ p x hp hx log).trans generated
  have images : t.imagesMatch (image (f n)) ((T K f h A).firstProof r) = true :=
    V19OpeningMembership.firstOpening_imagesMatch _ log emits
  obtain ⟨_,_,_,_,verified,_,_,_⟩ := (S K f).recordedFirst_fields (T K f h A) recorded
  have valid : ((T K f h A).firstProof r).verify (prim K f (n := n)) = true :=
    Eq.mp (congrArg (fun H => ((T K f h A).firstProof r).verify H = true)
      (V19ParsedOpening.scheduled_primitives K f h A)) verified
  refine ⟨valid,images,?_⟩
  intro wire
  unfold V19MeasuredSuffix.readAt
  rw [recorded]
  change V19FallbackCheckpoint.completedIndex (prim K f (n := n)) t ((T K f h A).firstProof r) wire = _
  change t.imagesMatch (prim K f (n := n)).image ((T K f h A).firstProof r) = true at images
  simp [V19FallbackCheckpoint.completedIndex, valid, images, V19NativeParentRead.nativeIndex]
  rfl

/-- The complete opening decoded from this disclosure is the public record
of the measured prefix, and its ordered leaf words are the parsed images. -/
theorem parsed_images {prior : Transcript} (O : V19ParsedOpening.ParsedAt Q K f h A prior)
    (p : Disclosure (D n) (shape K f h A)) (hp : p ∈ (publicLaw (f n) _).support)
    (σ pad₁ : Bits (N K f (n := n))) (a : Early K f (n := n) (messages := messages))
    (same : (earlyOnTree K f h A Q (firstFromDisclosure (imageCode (D := D) (n := n)) _ p) σ pad₁ a).1 = prior)
    (nonzero : (earlyOnTree K f h A Q (firstFromDisclosure (imageCode (D := D) (n := n)) _ p) σ pad₁ a).2 ≠ 0) :
    let tree := firstFromDisclosure (imageCode (D := D) (n := n)) (shape K f h A) p
    ∃ (r : (T K f h A).First) (log : List Done) (top : HonestOpening.NodeRecord)
        (pubs : Fin (N K f (n := n)) → FirstTree),
      (S K f).recordedFirst (T K f h A) prior = some (σ,r) ∧
      completion tree.firstOrder (firstWire K f Q tree a) = some log ∧
      firstOpeningOnTree log tree = some (.parent top _ pubs) ∧
      (T K f h A).firstProof r = .parent top _ pubs ∧
      (∀ i, (O.children i).imagesAgree A (N K f (n := n)) h (pubs i)) ∧
      ∀ i : Fin (N K f (n := n)), V19ResidualPrior.Images A (N K f (n := n)) h
        (1+i.val*subtreeSize (depth n)) (p.1 i) (O.children i) := by
  dsimp only
  let tree := firstFromDisclosure (imageCode (D := D) (n := n)) (shape K f h A) p
  obtain ⟨r,log,recorded,complete,generated⟩ := opening_at_early K f h A Q tree σ pad₁ a prior same nonzero
  obtain ⟨top,pubs,decoded,agrees⟩ := O.disclosed σ r recorded
  have parent : firstOpeningOnTree log tree = some (.parent top _ pubs) := generated.trans (congrArg some decoded)
  obtain ⟨x,hx⟩ := (residualLaw (f n) (shape K f h A) p).support_nonempty
  have emits := (firstOpening_assemble (f n) (sourceCode (D := D) (n := n)) (image (f n))
    (imageCode (D := D) (n := n)) (image_pad (f n)) _ p x hp hx log).trans parent
  refine ⟨r,log,top,pubs,recorded,complete,parent,decoded,agrees,?_⟩
  exact V19ResidualPrior.root_images_of_opening A (N K f (n := n)) h (Nat.zero_lt_succ _) p x hp hx
    O.children log top pubs emits agrees

/-- Every supported residual at this measured disclosure has the unguarded
native second index, with the first-opening gate already discharged. -/
theorem readAt_on_disclosure (prior : Transcript) (p : Disclosure (D n) (shape K f h A))
    (hp : p ∈ (publicLaw (f n) _).support) (σ pad₁ : Bits (N K f (n := n)))
    (a : Early K f (n := n) (messages := messages))
    (same : (earlyOnTree K f h A Q (firstFromDisclosure (imageCode (D := D) (n := n)) _ p) σ pad₁ a).1 = prior)
    (nonzero : (earlyOnTree K f h A Q (firstFromDisclosure (imageCode (D := D) (n := n)) _ p) σ pad₁ a).2 ≠ 0)
    (x : Residual n (shape K f h A)) (hx : x ∈ (residualLaw (f n) _ p).support) (wire : Transcript) :
    let t := assemble (sourceCode (D := D) (n := n)) (shape K f h A) p x
    V19MeasuredSuffix.readAt K f h A prior wire t =
      V19NativeParentRead.nativeIndex t.secondTree (N K f (n := n)) t.secondTree.postorder wire := by
  obtain ⟨r,log,recorded,_,generated⟩ := opening_at_early K f h A Q _ σ pad₁ a prior same nonzero
  exact (readAt_of_recorded K f h A recorded p log generated hp x hx).2.2 wire

/-- Image agreement transfers the sampler's conditional residual mass to
the parsed opened tape product for every residual, including zero mass. -/
theorem parsed_residual_mass {prior : Transcript} (O : V19ParsedOpening.ParsedAt Q K f h A prior)
    (p : Disclosure (D n) (shape K f h A)) (hp : p ∈ (publicLaw (f n) _).support)
    (σ pad₁ : Bits (N K f (n := n))) (a : Early K f (n := n) (messages := messages))
    (same : (earlyOnTree K f h A Q (firstFromDisclosure (imageCode (D := D) (n := n)) _ p) σ pad₁ a).1 = prior)
    (nonzero : (earlyOnTree K f h A Q (firstFromDisclosure (imageCode (D := D) (n := n)) _ p) σ pad₁ a).2 ≠ 0)
    (x : Residual n (shape K f h A)) :
    (residualLaw (f n) (shape K f h A) p x).toReal =
      V19ResidualPrior.rootPrior A (N K f (n := n)) h Q (Nat.zero_lt_succ _) O.children
        (V19ResidualPrior.rootEquiv A (N K f (n := n)) h (Nat.zero_lt_succ _) x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,images⟩ := parsed_images K f h A Q O p hp σ pad₁ a same nonzero
  exact V19ResidualPrior.root_opened_mass A (N K f (n := n)) h Q (Nat.zero_lt_succ _) p hp O.children
    images O.positive x

end Selected
end
end OwfCommit.V19DisclosureOpened
