import V19HonestProofRecorded

/-! A decomposition of the original local decoder into separately checked continuations, without changing its acceptance rule. -/
namespace OwfCommit.V19HonestProofDecoder

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19HonestProofCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open V19HonestProofPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open V19HonestProofEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open V19HonestProofHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open V19HonestProofPublic (original root)
open V19HonestProofView (later)
open V19HonestProofCodec (Canonical)
open V19HonestProofStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open V19HonestProofGuard (Blueprint)
open V19PublicKey V19IndexedWireHash
open V19HonestProofSetup (Ready)
open V19HonestProofCodec (first_restore second_restore)
open V19HonestProofGate (Encoded rootBits decodeFirst extract wireFirst decodeSecond afterSecond)
open TwoPhaseCommitment.CopySetup (checkedFirst recordedFirst)
open V19HonestProofChecked (checked)
open V19HonestProofRecorded (tail)
open private OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked
  OwfCommit.TwoPhaseCommitment.CopySetup.decode from TwoPhaseCommitment
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {H : Primitives} {n a b s d : ℕ} (S : CopySetup H n) (T : TreeCode H n a b s d)
    (t : Transcript) (h : Header n S.keyWidth) (word : Word) (l : Transcript)
    (bit : Bool) (w : Word)

def short : Option (Copy n) := do
  if !(l.all (fun p => p.1.isEmpty && p.2.isEmpty)) then none else
    let (seed, p) ← S.parseMasked word
    let σ ← decodeBits (n+1) w
    if (H.targetHash (List.ofFn h.key) (List.ofFn σ) == h.hash) &&
        (bit.xor (H.bitHash (List.ofFn seed) (List.ofFn σ)) == p) then
      some (.branch1 bit (List.ofFn h.key) (List.ofFn seed) σ h.hash p)
    else none

def lastTest (f : T.First) (mask : Word) (tree : Tree) (idx : Bits (n+1)) :=
  (T.secondEncode tree == w) && (T.firstEncode (T.firstFromTree tree) == T.firstEncode f) &&
    (T.secondWire tree == secondPart (r₁ := a) (r₂ := b) t) &&
    (tree.firstIndex == List.ofFn (T.firstRoot f)) &&
    (List.ofFn (maskBit idx bit) == mask) && tree.verify H

def last (σ : Bits (n+1)) (f : T.First) (mask ack : Word) : Option (Copy n) := do
  if ack ≠ [] then none else
    let p₂ ← decodeBits (n+1) mask
    let tree ← T.secondDecode f w
    let idx ← decodeBits (n+1) tree.secondIndex
    if lastTest T t bit w f mask tree idx then
      some (.branch2 bit (List.ofFn h.key) σ (T.firstRoot f) idx h.mask p₂ h.hash tree)
    else none

def long : Option (Copy n) := do
  let (σ,f) ← S.checkedFirst T t h word
  let (mask,ack) ← l[b]?
  last S T t h bit w σ f mask ack

def select (v : Word) : Option (Copy n) :=
  let e := V19HonestProofPeek.get (tail a t) 0
  let l := (tail a t).drop 1
  if v = [] then none else
  if e.2 = [true] then
    if h.second then long S T t h e.1 l (single v) (v.drop 1)
    else short S h e.1 l (single v) (v.drop 1)
  else none

theorem model (v : Word) : (S.copyCode T).decode t v =
    if t.length ≠ CopySetup.rounds (r₁ := a) (r₂ := b) then none else
    (S.parseHeader (r₁ := a) t).bind fun h => select S T t h v := by
  change S.decode T t v = _
  rw [OwfCommit.TwoPhaseCommitment.CopySetup.decode]
  split
  · rfl
  · apply congrArg (Option.bind (S.parseHeader (r₁ := a) t))
    funext h
    unfold select V19HonestProofRecorded.tail
    cases v with
    | nil => rfl
    | cons b v =>
      generalize (t.drop a).drop 2 = s
      rcases s with _|⟨⟨u,(_|⟨(_|_),(_|⟨d,t'⟩)⟩)⟩,r⟩ <;> rfl

variable {S T t h word l bit w} {c : Copy n}

theorem short_sound (ok : short S h word l bit w = some c) :
    c.bit = bit ∧ c.verify H = true := by
  unfold short at ok
  split at ok
  · contradiction
  obtain ⟨⟨seed,p⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨σ,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i test
    obtain rfl := Option.some.inj ok
    exact ⟨rfl,test⟩
  · contradiction

theorem last_sound {σ : Bits (n+1)} {f : T.First} {mask ack : Word}
    (first : S.checkedFirst T t h word = some (σ,f))
    (ok : last S T t h bit w σ f mask ack = some c) :
    c.bit = bit ∧ c.verify H = true := by
  unfold last at ok
  split at ok
  · contradiction
  obtain ⟨p,hp,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tree,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨idx,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i test
    obtain rfl := Option.some.inj ok
    simp only [lastTest,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨⟨_,rootEq⟩,maskEq⟩,valid⟩ := test
    obtain ⟨_,_,_,mask1,digest⟩ := S.checkedFirst_fields T first
    have mask2 := List.ofFn_injective (maskEq.trans (CopySetup.decodeBits_word hp))
    refine ⟨rfl,?_⟩
    simp only [Copy.verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨digest,rootEq⟩,CopySetup.decodeBits_word hx⟩,mask1⟩,mask2⟩,valid⟩
  · contradiction

theorem long_sound (ok : long S T t h word l bit w = some c) :
    c.bit = bit ∧ c.verify H = true := by
  unfold long at ok
  obtain ⟨⟨σ,f⟩,hs,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨mask,ack⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact last_sound (bit := bit) (w := w) (mask := mask) (ack := ack) hs ok

theorem sound (ok : (S.copyCode T).decode t w = some c) :
    c.bit = single w ∧ c.verify H = true := by
  rw [model] at ok
  split at ok
  · contradiction
  obtain ⟨h,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  unfold select at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · split at ok
    · exact long_sound ok
    · exact short_sound ok
  · contradiction

end OwfCommit.V19HonestProofDecoder
