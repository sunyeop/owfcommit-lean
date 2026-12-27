import OwfCommit.Trees.ThresholdParameters
import OwfCommit.Commitment.ToeplitzMask
import OwfCommit.Arguments.Soundness.SequentialSoundness

/-!
# A common schedule for all public threshold choices

The grid enumerates the source, internal and root parameters. The sender uses the
required prefix of a common tape allocation. Changing thresholds preserves the public
round counts and the receiver's tape widths.
-/

namespace OwfCommit.ProtocolGrid

open ThresholdParameters NativeHonestTree NativeTreeProtocol NativeTape.Reader
open HonestOpening TwoPhaseCommitment

noncomputable section

private def digits : (n : ℕ) → (Fin n → Fin 7) ≃ Fin (7^n)
  | 0 => ⟨fun _ => 0, fun _ => Fin.elim0, fun _ => Subsingleton.elim _ _,
      fun i => by apply Fin.ext; have h := i.isLt; change i.val < 1 at h; omega⟩
  | n+1 =>
    let split : (Fin (n+1) → Fin 7) ≃ ((Fin n → Fin 7) × Fin 7) :=
      ⟨fun f => (Fin.tail f, f 0), fun xy => Fin.cons xy.2 xy.1,
        fun f => Fin.cons_self_tail f, fun xy => by simp⟩
    split.trans ((Equiv.prodCongr (digits n) (Equiv.refl _)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ 7 n).symm)))

/-- Consecutive public indices enumerate each threshold choice once,
using base seven for the internal coordinates. -/
def gridIndex (n N : ℕ) : Grid n N ≃ Fin (n * 7^(depth n) * (N+1)) :=
  let sourceAndDigits := (Equiv.prodCongr (Equiv.refl (Fin n)) (digits (depth n))).trans finProdFinEquiv
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr sourceAndDigits (Equiv.refl (Fin (N+1)))).trans finProdFinEquiv)

private def timing (s : NodeSpec) : NodeSpec :=
  { s with hashWidth := 0, hashFit := Nat.zero_le _ }

private def timedShape : Shape → Shape
  | .source id p q => .source id (timing p) (timing q)
  | .parent id p q arity ch => .parent id (timing p) (timing q) arity (fun i => timedShape (ch i))

private def timingJobs (jobs : Jobs) : Jobs := jobs.map fun job => (job.1,timing job.2)

private theorem timingJobs_flat {m : ℕ} (jobs : Fin m → Jobs) :
    timingJobs (List.ofFn jobs).flatten = (List.ofFn fun i => timingJobs (jobs i)).flatten := by
  simp [timingJobs, List.map_flatten, List.map_ofFn, Function.comp_def]

private theorem timed_phases (s : Shape) :
    firstSources (timedShape s) = timingJobs (firstSources s) ∧
    firstParents (timedShape s) = timingJobs (firstParents s) ∧
    secondOrder (timedShape s) = timingJobs (secondOrder s) := by
  induction s with
  | source => exact ⟨rfl,rfl,rfl⟩
  | parent id p q arity ch ih =>
    have app : ∀ xs ys, timingJobs (xs++ys) = timingJobs xs ++ timingJobs ys := fun _ _ => List.map_append ..
    simp only [timedShape, firstSources, firstParents, secondOrder, app, timingJobs_flat,
      (fun i => (ih i).1), (fun i => (ih i).2.1), (fun i => (ih i).2.2)]
    exact ⟨trivial,rfl,rfl⟩

private theorem clock_timing (jobs : Jobs) : clock (timingJobs jobs) = clock jobs := by
  simp only [clock, timingJobs, List.map_map, Function.comp_def]
  rfl

private theorem table_timing (jobs : Jobs) : (table (timingJobs jobs)).width = (table jobs).width := by
  induction jobs with
  | nil => rfl
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    change (rowTape N.challenges N.outputWidth).width + (table (timingJobs jobs)).width =
      (rowTape N.challenges N.outputWidth).width + (table jobs).width
    rw [ih]

private theorem timings_widths {n d N : ℕ} (θ θ' : Grid n N) (h : output n 0 < n) (j : ℕ) :
    (timing (widths d θ h j).1,timing (widths d θ h j).2) =
      (timing (widths d θ' h j).1,timing (widths d θ' h j).2) := by
  cases j <;> rfl

private theorem timings_regular (w w' : ℕ → NodeSpec × NodeSpec)
    (same : ∀ j, (timing (w j).1,timing (w j).2) = (timing (w' j).1,timing (w' j).2))
    (j id : ℕ) : timedShape (Shape.regular w j id) = timedShape (Shape.regular w' j id) := by
  induction j generalizing id with
  | zero => exact congrArg (fun p => Shape.source id p.1 p.2) (same 0)
  | succ j ih =>
    change Shape.parent id (timing (w (j+1)).1) (timing (w (j+1)).2) 7 _ =
      Shape.parent id (timing (w' (j+1)).1) (timing (w' (j+1)).2) 7 _
    have tails : (fun x : Fin 7 => timedShape (Shape.regular w j (id+1+x.val*subtreeSize j))) =
        fun x => timedShape (Shape.regular w' j (id+1+x.val*subtreeSize j)) := funext fun _ => ih _
    exact congrArg₂ (fun p ds => Shape.parent id p.1 p.2 7 ds) (same (j+1)) tails

private theorem timed_tree {n d N : ℕ} (θ θ' : Grid n N) (h : output n 0 < n) (hN : 0 < N) :
    timedShape (tree d θ h hN) = timedShape (tree d θ' h hN) := by
  change Shape.parent 0 (timing (ThresholdParameters.rootSpec n N θ.2.2 hN false))
    (timing (ThresholdParameters.rootSpec n N θ.2.2 hN true)) N _ =
    Shape.parent 0 (timing (ThresholdParameters.rootSpec n N θ'.2.2 hN false))
      (timing (ThresholdParameters.rootSpec n N θ'.2.2 hN true)) N _
  apply congrArg (Shape.parent 0 _ _ N)
  funext i
  exact timings_regular _ _ (timings_widths θ θ' h) _ _

def firstClock (s : Shape) : ℕ := clock (firstSources s ++ firstParents s)
def secondClock (s : Shape) : ℕ := clock (secondOrder s)

/-- Changing a hash threshold changes only sender seed widths. All rounds
and all receiver suffix tape sizes stay the same. -/
theorem clock_width_agreement {n d N : ℕ} (θ θ' : Grid n N) (h : output n 0 < n) (hN : 0 < N) :
    firstClock (tree d θ h hN) = firstClock (tree d θ' h hN) ∧
    secondClock (tree d θ h hN) = secondClock (tree d θ' h hN) ∧
    (receiver (tree d θ h hN)).width = (receiver (tree d θ' h hN)).width := by
  let a := tree d θ h hN
  let b := tree d θ' h hN
  have erase : timedShape a = timedShape b := timed_tree θ θ' h hN
  obtain ⟨as,ap,ar⟩ := timed_phases a
  obtain ⟨bs,bp,br⟩ := timed_phases b
  have first : timingJobs (firstSources a ++ firstParents a) = timingJobs (firstSources b ++ firstParents b) := by
    simp only [show ∀ xs ys, timingJobs (xs++ys) = timingJobs xs ++ timingJobs ys from fun _ _ => List.map_append ..,
      ← as, ← ap, ← bs, ← bp, erase]
  have second : timingJobs (secondOrder a) = timingJobs (secondOrder b) := ar.symm.trans ((congrArg secondOrder erase).trans br)
  change firstClock a = firstClock b ∧ secondClock a = secondClock b ∧ (receiver a).width = (receiver b).width
  refine ⟨(clock_timing _).symm.trans ((congrArg clock first).trans (clock_timing _)),
    (clock_timing _).symm.trans ((congrArg clock second).trans (clock_timing _)), ?_⟩
  change (table (firstSources a ++ firstParents a)).width + (table (secondOrder a)).width =
    (table (firstSources b ++ firstParents b)).width + (table (secondOrder b)).width
  apply congrArg₂ Nat.add
  · exact (table_timing _).symm.trans ((congrArg (fun jobs => (table jobs).width) first).trans (table_timing _))
  · exact (table_timing _).symm.trans ((congrArg (fun jobs => (table jobs).width) second).trans (table_timing _))

private def resizeBits {a b : ℕ} (h : a ≤ b) : Bits b ≃ Bits (a+(b-a)) :=
  Equiv.arrowCongr (finCongr (Nat.add_sub_of_le h)).symm (Equiv.refl Bool)

/-- A fixed choice sees its actual leading bits of the common tape. -/
def prefixBits {a b : ℕ} (h : a ≤ b) (s : Bits b) : Bits a :=
  (splitTape a (b-a) (resizeBits h s)).1

theorem prefixBits_apply {a b : ℕ} (h : a ≤ b) (s : Bits b) (i : Fin a) :
    prefixBits h s i = s (Fin.castLE h i) := by
  rfl

/-- The unconsumed suffix leaves the original tape exactly uniform. -/
theorem prefix_uniform {a b : ℕ} (h : a ≤ b) :
    (PMF.uniformOfFintype (Bits b)).map (prefixBits h) = PMF.uniformOfFintype (Bits a) := by
  let split := splitTape a (b-a)
  let large := PMF.uniformOfFintype (Bits b)
  let aligned := PMF.uniformOfFintype (Bits (a+(b-a)))
  change large.map ((Prod.fst ∘ split) ∘ (resizeBits h)) = _
  rw [← PMF.map_comp, PermutationDecoder.map_uniform (resizeBits h), ← PMF.map_comp]
  have independent := law_pair (bits a) (bits (b-a))
  change aligned.map split = _ at independent
  rw [independent]
  simp only [law_bits, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (PMF.uniformOfFintype (Bits a)).bind
    (fun x => (PMF.uniformOfFintype (Bits (b-a))).map (Function.const _ x)) = _
  simp only [PMF.map_const, PMF.bind_pure]

private def adaptTapes {H input r₁ r₂ s r s' r' : _} (T : TreeCode H input r₁ r₂ s r)
    (useSender : Bits s' → Bits s) (useReceiver : Bits r' → Bits r) : TreeCode H input r₁ r₂ s' r' where
  First := T.First
  firstSend s := T.firstSend (useSender s)
  firstReply r := T.firstReply (useReceiver r)
  firstPrivate s := T.firstPrivate (useSender s)
  firstOpen s := T.firstOpen (useSender s)
  firstFromTree := T.firstFromTree
  firstProof := T.firstProof
  firstProjection := T.firstProjection
  firstRoot := T.firstRoot
  firstWire := T.firstWire
  firstEncode := T.firstEncode
  firstDecode := T.firstDecode
  firstCodec := T.firstCodec
  secondSend s := T.secondSend (useSender s)
  secondReply r := T.secondReply (useReceiver r)
  secondPrivate s := T.secondPrivate (useSender s)
  secondOpen s := T.secondOpen (useSender s)
  secondWire := T.secondWire
  secondEncode := T.secondEncode
  secondDecode := T.secondDecode
  secondCodec := T.secondCodec
  honest s r := T.honest (useSender s) (useReceiver r)
  honestFirst s r := T.honestFirst (useSender s) (useReceiver r)
  honestSecond s r := T.honestSecond (useSender s) (useReceiver r)

def firstVariant {n N : ℕ} (h : output n 0 < n) : Grid n N :=
  (⟨0, by omega⟩, fun _ => 0, 0)

def normalShape (d pred : ℕ) {n : ℕ} (h : output n 0 < n) : Shape :=
  tree d (firstVariant (N := pred+1) h) h (Nat.zero_lt_succ _)

def senderWidthAt {n : ℕ} (d pred : ℕ) (h : output n 0 < n) (θ : Grid n (pred+1)) : ℕ :=
  (sender (pad (m := n) (inputWidth n d)) (tree d θ h (Nat.zero_lt_succ _)) (pred+1)).width

/-- The exact largest sender tape among the finite threshold choices. -/
def senderMax {n : ℕ} (d pred : ℕ) (h : output n 0 < n) : ℕ :=
  Finset.univ.sup (senderWidthAt d pred h)

theorem senderWidth_le {n : ℕ} (d pred : ℕ) (h : output n 0 < n) (θ : Grid n (pred+1)) :
    senderWidthAt d pred h θ ≤ senderMax d pred h := Finset.le_sup (Finset.mem_univ θ)

def normalCode {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1)) :
    TreeCode (NativeTreeProtocol.primitives (image f) target mask) pred
      (firstClock (normalShape d pred h)) (secondClock (normalShape d pred h))
      (senderMax d pred h) (receiver (normalShape d pred h)).width := by
  have same := clock_width_agreement (d := d) θ (firstVariant h) h (Nat.zero_lt_succ _)
  have shared :
      TreeCode (NativeTreeProtocol.primitives (image f) target mask) pred
        (firstClock (tree d θ h (Nat.zero_lt_succ _))) (secondClock (tree d θ h (Nat.zero_lt_succ _)))
        (senderMax d pred h) (receiver (normalShape d pred h)).width :=
    adaptTapes (ThresholdParameters.code f θ h target mask)
      (prefixBits (senderWidth_le d pred h θ)) (prefixBits same.2.2.le)
  exact same.1 ▸ same.2.1 ▸ shared

open NativeTargetHash (Family)

/-- A single fixed-size serialization of the shift and TCR key. The code
uses the same readout at every threshold and repetition. -/
structure KeyWire (F : Family) where
  width : ℕ → ℕ
  read : (n : ℕ) → Bits (width n) → (F.Key n × Bits (F.input n))
  law : ∀ n, (PMF.uniformOfFintype (Bits (width n))).map (read n) = F.targetHashGame.keygen n

variable {F : Family}

def rootPred (F : Family) (n : ℕ) := F.width n-1

theorem rootWidth {n : ℕ} (h : output n 0 < n) : rootPred F n+1 = F.width n := by
  have ge := F.width_ge n
  unfold rootPred
  omega

def KeyWire.target (K : KeyWire F) (n : ℕ) (wire data : Message) : Message :=
  match InteractiveHashing.decodeBits (K.width n) wire, InteractiveHashing.decodeBits (F.width n) data with
  | some key, some x => F.shiftedHash n (K.read n key) x
  | _, _ => List.replicate (F.outputWidth n) false

theorem KeyWire.target_length (K : KeyWire F) (n : ℕ) (wire data : Message) :
    (K.target n wire data).length = F.outputWidth n := by
  unfold KeyWire.target
  split <;> simp [F.shiftedHash_length]

theorem KeyWire.target_native (K : KeyWire F) (n : ℕ) (a : Bits (K.width n)) (x : Bits (F.width n)) :
    K.target n (List.ofFn a) (List.ofFn x) = F.shiftedHash n (K.read n a) x := by
  simp [KeyWire.target]

private def fallbackPrimitives (target : Message → Message → Message) (mask : Message → Message → Bool) :
    Primitives where
  image _ := []
  nodeHash _ _ _ := []
  ihLabel _ index := index
  targetHash := target
  bitHash := mask

private def fallbackRecord (pred : ℕ) : NodeRecord where
  transcript := []
  index := List.ofFn (fun _ : Fin (pred+1) => false)
  seed := List.ofFn (fun _ : Fin (pred+1) => false)
  hashLength := 0

private def fallbackTree (pred : ℕ) : HonestOpening.Tree :=
  .leaf (fallbackRecord pred) (fallbackRecord pred) [] []

/- The exceptional branch of Copies sends the bit directly and never
   invokes a tree. These zero-round fields keep Schedule total. -/
private def fallbackCode (pred : ℕ) (target : Message → Message → Message)
    (mask : Message → Message → Bool) : TreeCode (fallbackPrimitives target mask) pred 0 0 0 0 where
  First := FirstTree
  firstSend _ _ := []
  firstReply _ _ _ := []
  firstPrivate _ _ _ := false
  firstOpen _ _ := TreeOpeningCodec.firstEncode (FirstTree.ofTree (fallbackTree pred))
  firstFromTree := FirstTree.ofTree
  firstProof := id
  firstProjection _ := rfl
  firstRoot _ _ := false
  firstWire _ := []
  firstEncode := TreeOpeningCodec.firstEncode
  firstDecode := TreeOpeningCodec.firstDecode
  firstCodec := TreeOpeningCodec.firstDecode_encode
  secondSend _ _ _ := []
  secondReply _ _ _ _ := []
  secondPrivate _ _ _ _ := false
  secondOpen _ _ _ := TreeOpeningCodec.treeEncode (fallbackTree pred)
  secondWire _ := []
  secondEncode := TreeOpeningCodec.treeEncode
  secondDecode := TreeOpeningCodec.secondDecode
  secondCodec := TreeOpeningCodec.secondDecode_ofTree
  honest _ _ :=
    ⟨fallbackTree pred, (fun _ => false), (fun _ => false), rfl, rfl,
      .leaf (fallbackRecord pred) (fallbackRecord pred) [] (by simp [labelMatches, fallbackPrimitives, fallbackRecord])
        (by simp [labelMatches, fallbackPrimitives, fallbackRecord])⟩
  honestFirst _ _ := ⟨rfl,rfl,rfl,rfl⟩
  honestSecond _ _ := ⟨rfl,rfl,rfl⟩

/-- One length of the ordinary copy grid, before repetition and outer XOR. -/
structure LengthCode where
  H : Primitives
  inputPred : ℕ
  variantsPred : ℕ
  firstRounds : ℕ
  secondRounds : ℕ
  sender : ℕ
  receiver : ℕ
  setup : CopySetup H inputPred
  select : Fin (variantsPred+1) → TreeCode H inputPred firstRounds secondRounds sender receiver

private def setup (K : KeyWire F) (n : ℕ) (H : Primitives)
    (target : H.targetHash = K.target n) : CopySetup H (rootPred F n) where
  keyWidth := K.width n
  seedWidth := rootPred F n+2
  outputWidth := F.outputWidth n
  hashWidth key σ := by rw [target]; exact K.target_length n _ _

def gridCount (n pred : ℕ) := n*7^(depth n)*(pred+2)

theorem gridCount_pos {n pred : ℕ} (h : output n 0 < n) : 0 < gridCount n pred := by
  have hn : 0 < n := by omega
  unfold gridCount
  positivity

def threshold {n pred : ℕ} (h : output n 0 < n) :
    Fin (gridCount n pred-1+1) ≃ Grid n (pred+1) :=
  (finCongr (Nat.sub_add_cancel (gridCount_pos (pred := pred) h))).trans (gridIndex n (pred+1)).symm

private def lengthCode {d : ℕ → ℕ} (K : KeyWire F) (f : (n : ℕ) → Bits n → Bits (d n))
    (n : ℕ) : LengthCode :=
  let pred := rootPred F n
  let target := K.target n
  let mask := ToeplitzMask.bitHash
  if h : output n 0 < n then
    let ref := normalShape (d n) pred h
    let H := NativeTreeProtocol.primitives (image (f n)) target mask
    ⟨H, pred, gridCount n pred-1, firstClock ref, secondClock ref, senderMax (d n) pred h,
      (NativeTape.Reader.receiver ref).width, setup K n H rfl,
      fun i => normalCode (f n) h target mask (threshold h i)⟩
  else
    let H := fallbackPrimitives target mask
    ⟨H,pred,0,0,0,0,0,setup K n H rfl,fun _ => fallbackCode pred target mask⟩

/-- Run the grid of threshold choices with independent tapes for each repetition. At
exceptional lengths use the fallback protocol. -/
def schedule {d : ℕ → ℕ} (K : KeyWire F) (f : (n : ℕ) → Bits n → Bits (d n)) : Schedule where
  primitives n := (lengthCode K f n).H
  normal n := decide (output n 0 < n)
  inputPred n := (lengthCode K f n).inputPred
  componentsPred n := (lengthCode K f n).variantsPred
  repetitionsPred n := SequentialSoundness.logSquaredRounds n-1
  firstRounds n := (lengthCode K f n).firstRounds
  secondRounds n := (lengthCode K f n).secondRounds
  treeSender n := (lengthCode K f n).sender
  treeReceiver n := (lengthCode K f n).receiver
  setup n := (lengthCode K f n).setup
  tree n i _ := (lengthCode K f n).select i

variable {d : ℕ → ℕ} (K : KeyWire F) (f : (n : ℕ) → Bits n → Bits (d n))

@[simp] theorem normal_iff (n : ℕ) : (schedule K f).normal n = true ↔ output n 0 < n := by
  simp [schedule]

theorem inputPred_eq (n : ℕ) : (schedule K f).inputPred n = rootPred F n := by
  simp [schedule, lengthCode]; split <;> rfl

theorem firstRounds_selected (n : ℕ) (h : output n 0 < n) (θ : Grid n ((schedule K f).inputPred n + 1)) :
    (schedule K f).firstRounds n = firstClock (tree (d n) θ h (Nat.zero_lt_succ _)) := by
  refine Eq.trans (b := firstClock (normalShape (d n) ((schedule K f).inputPred n) h)) ?_
    (clock_width_agreement (firstVariant h) θ h (Nat.zero_lt_succ _)).1
  simp [schedule, lengthCode, h]

theorem secondRounds_selected (n : ℕ) (h : output n 0 < n) (θ : Grid n ((schedule K f).inputPred n + 1)) :
    (schedule K f).secondRounds n = secondClock (tree (d n) θ h (Nat.zero_lt_succ _)) := by
  refine Eq.trans (b := secondClock (normalShape (d n) ((schedule K f).inputPred n) h)) ?_
    (clock_width_agreement (firstVariant h) θ h (Nat.zero_lt_succ _)).2.1
  simp [schedule, lengthCode, h]

theorem senderMax_eq (n : ℕ) (h : output n 0 < n) :
    (schedule K f).treeSender n = senderMax (d n) ((schedule K f).inputPred n) h := by
  simp [schedule, lengthCode, h]

theorem receiverWidth_eq (n : ℕ) (h : output n 0 < n) :
    (schedule K f).treeReceiver n =
      (receiver (normalShape (d n) ((schedule K f).inputPred n) h)).width := by
  simp [schedule, lengthCode, h]

theorem fallback_tape_widths (n : ℕ) (h : ¬ output n 0 < n) :
    (schedule K f).treeSender n = 0 ∧ (schedule K f).treeReceiver n = 0 := by
  simp [schedule, lengthCode, h]

theorem inputWidth (n : ℕ) (hn : 1 ≤ n) : (schedule K f).inputPred n+1 = F.width n := by
  rw [inputPred_eq]
  unfold rootPred
  have ge := F.width_ge n
  omega

theorem outputWidth (n : ℕ) : ((schedule K f).setup n).outputWidth = F.outputWidth n := by
  change (fun L : LengthCode => L.setup.outputWidth) (lengthCode K f n) = _
  by_cases h : output n 0 < n
  · rw [lengthCode, dite_eq_left h]; rfl
  · rw [lengthCode, dite_eq_right h]; rfl

theorem seedWidth (n : ℕ) : ((schedule K f).setup n).seedWidth = (schedule K f).inputPred n+2 := by
  change (fun L : LengthCode => L.setup.seedWidth = L.inputPred+2) (lengthCode K f n)
  by_cases h : output n 0 < n
  · rw [lengthCode, dite_eq_left h]; rfl
  · rw [lengthCode, dite_eq_right h]; rfl

theorem keyWidth (n : ℕ) : ((schedule K f).setup n).keyWidth = K.width n := by
  change (fun L : LengthCode => L.setup.keyWidth) (lengthCode K f n) = _
  by_cases h : output n 0 < n
  · rw [lengthCode, dite_eq_left h]; rfl
  · rw [lengthCode, dite_eq_right h]; rfl

theorem targetWire (n : ℕ) : ((schedule K f).primitives n).targetHash = K.target n := by
  simp [schedule, lengthCode]; split <;> rfl

theorem maskWire (n : ℕ) : ((schedule K f).primitives n).bitHash = ToeplitzMask.bitHash := by
  simp [schedule, lengthCode]; split <;> rfl

theorem maskUniversal (n : ℕ) :
    MaskHiding.TwoUniversal (TwoPhaseReplay.packetBitHash ((schedule K f).setup n)) :=
  ToeplitzMask.packetUniversal _ (maskWire K f n) (seedWidth K f n).ge

theorem repetitionCount (n : ℕ) :
    (schedule K f).repetitionsPred n+1 = SequentialSoundness.logSquaredRounds n := by
  apply Nat.sub_add_cancel
  exact Nat.le_max_left _ _

theorem componentsPred_normal (n : ℕ) (h : output n 0 < n) :
    (schedule K f).componentsPred n = gridCount n (rootPred F n)-1 := by
  simp [schedule, lengthCode, h]

theorem components_normal (n : ℕ) (h : output n 0 < n) :
    (schedule K f).componentsPred n+1 = n*7^(depth n)*(F.width n+1) := by
  rw [componentsPred_normal K f n h, Nat.sub_add_cancel (gridCount_pos h), gridCount]
  have w := rootWidth (F := F) h
  have : rootPred F n+2 = F.width n+1 := by omega
  rw [this]

def thresholdAt (n : ℕ) (h : output n 0 < n) :
    Fin ((schedule K f).componentsPred n+1) ≃ Grid n (rootPred F n+1) :=
  (finCongr (congrArg (· + 1) (componentsPred_normal K f n h))).trans (threshold h)

theorem repetition_same_code (n : ℕ) (i : Fin ((schedule K f).componentsPred n+1))
    (j j' : Fin ((schedule K f).repetitionsPred n+1)) :
    (schedule K f).tree n i j = (schedule K f).tree n i j' := rfl

/-- The checked native code at the indicated grid component, with its tape
projection and the common schedule index types. -/
theorem threshold_code (n : ℕ) (h : output n 0 < n) (i : Fin ((schedule K f).componentsPred n+1))
    (j : Fin ((schedule K f).repetitionsPred n+1)) :
    HEq ((schedule K f).tree n i j)
      (normalCode (f n) h (K.target n) ToeplitzMask.bitHash (thresholdAt K f n h i)) := by
  let agree (L : LengthCode) :=
    ∀ e : L.variantsPred = gridCount n (rootPred F n)-1, ∀ i : Fin (L.variantsPred+1),
      HEq (L.select i) (normalCode (f n) h (K.target n) ToeplitzMask.bitHash
        (threshold h (finCongr (congrArg (· + 1) e) i)))
  have exactCode : agree (lengthCode K f n) := by
    rw [lengthCode, dite_eq_left h]
    intro e i
    have proof : e = rfl := Subsingleton.elim _ _
    cases proof
    rfl
  exact exactCode (componentsPred_normal K f n h) i

/-- Transfer an indexed property through the dependent scheduled selector. -/
theorem threshold_induction (n : ℕ) (h : output n 0 < n) (i : Fin ((schedule K f).componentsPred n+1))
    (j : Fin ((schedule K f).repetitionsPred n+1))
    (P : Grid n (rootPred F n+1) → ∀ {H input r₁ r₂ s r}, TreeCode H input r₁ r₂ s r → Prop)
    (prove : ∀ θ, P θ (normalCode (f n) h (K.target n) ToeplitzMask.bitHash θ)) :
    P (thresholdAt K f n h i) ((schedule K f).tree n i j) := by
  let agree (L : LengthCode) :=
    ∀ e : L.variantsPred = gridCount n (rootPred F n)-1, ∀ i : Fin (L.variantsPred+1),
      P (threshold h (finCongr (congrArg (·+1) e) i)) (L.select i)
  have exactCode : agree (lengthCode K f n) := by
    rw [lengthCode, dite_eq_left h]
    intro e i
    have proof : e = rfl := Subsingleton.elim _ _
    cases proof
    exact prove (threshold h i)
  exact exactCode (componentsPred_normal K f n h) i

private def keyBitsEquiv (n : ℕ) : Bits ((schedule K f).setup n).keyWidth ≃ Bits (K.width n) :=
  Equiv.arrowCongr (finCongr (keyWidth K f n)) (Equiv.refl Bool)

/-- The uniform receiver tape samples exactly the native shifted TCR key,
with the branch bit and scheduled suffix tapes occupying other coordinates. -/
theorem scheduledKey_law (n r : ℕ) :
    let S := (schedule K f).setup n
    (PMF.uniformOfFintype (Bits (S.receiverCoins r))).map
        (fun tape => K.read n (keyBitsEquiv K f n (S.key tape))) = F.targetHashGame.keygen n := by
  let S := (schedule K f).setup n
  have h : S.keyWidth ≤ S.receiverCoins r := by simp [CopySetup.receiverCoins]
  have same : S.key (receiver := r) = prefixBits h := by
    funext tape i
    rw [prefixBits_apply]
    rfl
  change (PMF.uniformOfFintype _).map ((K.read n ∘ keyBitsEquiv K f n) ∘ S.key) = _
  rw [same, ← PMF.map_comp, prefix_uniform, ← PMF.map_comp, PermutationDecoder.map_uniform, K.law]

private theorem depth_power_le (n : ℕ) : 2^depth n ≤ 2*(n+1) := by
  by_cases big : 1 < n
  · have hp := Nat.clog_pos (b := 2) (by decide) big
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have lower := Nat.pow_pred_clog_lt_self (b := 2) (by decide) big
    rw [hj, Nat.pred_succ] at lower
    unfold depth
    rw [hj, pow_succ, mul_comm (2^j) 2]
    exact Nat.mul_le_mul_left 2 (by omega)
  · have small : n = 0 ∨ n = 1 := by omega
    rcases small with rfl | rfl <;> decide

/-- A direct polynomial count for the scheduled grid, including every
log-squared repetition and the single exceptional component. -/
theorem copiesBound (n : ℕ) :
    (schedule K f).copies.count n ≤ 8*(n+1)^6*(F.width n+1) := by
  have power : 7^depth n ≤ (2*(n+1))^3 := by
    calc
      _ ≤ 8^depth n := Nat.pow_le_pow_left (by decide) _
      _ = (2^depth n)^3 := by rw [show (8 : ℕ) = 2^3 from rfl, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (depth_power_le n) _
  have count : (schedule K f).componentsPred n+1 ≤ 8*(n+1)^4*(F.width n+1) := by
    by_cases h : output n 0 < n
    · rw [components_normal K f n h]
      calc
        _ ≤ (n+1)*(2*(n+1))^3*(F.width n+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) power)
        _ = _ := by ring
    · have zero : (schedule K f).componentsPred n = 0 := by simp [schedule, lengthCode, h]
      rw [zero]
      exact Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ (8*(n+1)^4*(F.width n+1)) * (n+1)^2 :=
      Nat.mul_le_mul count ((repetitionCount K f n).le.trans (SequentialSoundness.logSquaredRounds_le n))
    _ = _ := by ring

end
end OwfCommit.ProtocolGrid
