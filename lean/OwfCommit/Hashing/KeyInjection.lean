import OwfCommit.Hashing.PublicHashKey
import OwfCommit.Commitment.PublicStop

/-! Inject an independently supplied key in one scheduled copy. All other
receiver tapes and the branch bit and tree coins of this copy stay fixed. -/
namespace OwfCommit.KeyInjection
open TwoPhaseCommitment SharedCommitment PublicHashKey
open scoped Classical
noncomputable section
variable (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n))

abbrev Tape := Bits (A.copies.receiverCoins n)
abbrev Rest := (Bool × Bits (A.treeReceiver n)) ×
  ({j : Fin (A.copies.count n) // j ≠ i} → Bits (A.copies.receiverWidth n))

private def unpack : Tape A n ≃ (Fin (A.copies.count n) → Bits (A.copies.receiverWidth n)) where
  toFun := A.copies.receiverTape n
  invFun tapes j := tapes (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv r := by funext j; exact congrArg r (finProdFinEquiv.apply_symm_apply j)
  right_inv tapes := by funext j u; simp [Copies.receiverTape]

def layout : Tape A n ≃ Bits (A.setup n).keyWidth × Rest A n i :=
  (unpack A n).trans ((Equiv.funSplitAt i _).trans
    ((Equiv.prodCongr ((A.setup n).receiverTapeEquiv (receiver := A.treeReceiver n)) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)))

theorem layout_read (r : Tape A n) :
    layout A n i r = ((A.setup n).key (A.copies.receiverTape n r i),
      ((A.setup n).branch (A.copies.receiverTape n r i), (A.setup n).receiverTreeTape (A.copies.receiverTape n r i)),
      fun j => A.copies.receiverTape n r j.1) := rfl

def inject (key : Bits (A.setup n).keyWidth) (z : Rest A n i) : Tape A n := (layout A n i).symm (key,z)

theorem read_inject (key : Bits (A.setup n).keyWidth) (z : Rest A n i) :
    (A.setup n).key (A.copies.receiverTape n (inject A n i key z) i) = key ∧
    (A.setup n).branch (A.copies.receiverTape n (inject A n i key z) i) = z.1.1 ∧
    (A.setup n).receiverTreeTape (A.copies.receiverTape n (inject A n i key z) i) = z.1.2 ∧
    ∀ j : {j : Fin (A.copies.count n) // j ≠ i}, A.copies.receiverTape n (inject A n i key z) j.1 = z.2 j := by
  have same := (layout A n i).apply_symm_apply (key,z)
  change layout A n i (inject A n i key z) = _ at same
  rw [layout_read] at same
  exact ⟨congrArg Prod.fst same, congrArg (fun p => p.2.1.1) same,
    congrArg (fun p => p.2.1.2) same, fun j => congrArg (fun p => p.2.2 j) same⟩

theorem replay {M O : Type} (before : Rest A n i → PMF M)
    (after : M → Tape A n → PMF O) :
    ((PMF.uniformOfFintype (Tape A n)).bind fun r =>
      (before (layout A n i r).2).bind fun m => after m r) =
    ((PMF.uniformOfFintype (Rest A n i)).bind fun z => (before z).bind fun m =>
      (PMF.uniformOfFintype (Bits (A.setup n).keyWidth)).bind fun k => after m (inject A n i k z)) := by
  have eq := PermutationDecoder.map_uniform (layout A n i).symm
  rw [← eq, PMF.bind_map, NativeTape.Reader.uniform_pair]
  simp only [PMF.bind_bind,PMF.bind_map]
  rw [PMF.bind_comm]
  congr 1
  funext z
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  exact PMF.bind_comm _ _ _

private abbrev P := A.copies.protocol
variable (R : PublicStop.Rule) (normal : A.normal n = true)
variable (key : Bits (A.setup n).keyWidth) (z : Rest A n i)

include normal

/-- The real receiver sends the same reply at all other scheduled copies. -/
theorem other_reply (j : Fin (A.copies.count n)) (different : j ≠ i)
    (t u : Transcript) (offset : t.length = j.val * A.copies.span n)
    (inside : u.length < A.copies.span n) (m : Message) (other : Bits (A.setup n).keyWidth) :
    (R.protocol (P A)).reply n (inject A n i key z) (t++u) m =
    (R.protocol (P A)).reply n (inject A n i other z) (t++u) m := by
  simp only [PublicStop.Rule.protocol, P, A.copies.reply_at_copy n normal _ j t u offset inside m,
    (read_inject A n i key z).2.2.2 ⟨j,different⟩, (read_inject A n i other z).2.2.2 ⟨j,different⟩]

/-- Before the selected mask is sent, even an arbitrary history gets the
same receiver action for all challenge keys. -/
theorem before_key (t u : Transcript) (offset : t.length = i.val * A.copies.span n)
    (early : u.length < A.firstRounds n) (m : Message) (other : Bits (A.setup n).keyWidth) :
    (R.protocol (P A)).reply n (inject A n i key z) (t++u) m =
    (R.protocol (P A)).reply n (inject A n i other z) (t++u) m := by
  have inside : u.length < A.copies.span n := by
    change u.length < A.firstRounds n + 3 + A.secondRounds n + 1
    omega
  simp only [PublicStop.Rule.protocol, P, A.copies.reply_at_copy n normal _ i t u offset inside m]
  congr 1
  change (A.setup n).replyWire _ _ u m = (A.setup n).replyWire _ _ u m
  simp only [CopySetup.replyWire,early,ite_true,(read_inject A n i key z).2.2.1,(read_inject A n i other z).2.2.1]

/-- The actual wire verifier either suppresses the reply on public abort or
publishes the injected bits. It accepts every legal first mask at this slot. -/
theorem at_key (t u : Transcript) (offset : t.length = i.val * A.copies.span n)
    (boundary : u.length = A.firstRounds n) (m : Message) :
    (R.protocol (P A)).reply n (inject A n i key z) (t++u) m =
      if R.valid n (t++u) && R.senderOK n (t++u) m &&
        (InteractiveHashing.decodeBits (A.inputPred n+1) m).isSome then List.ofFn key else [] := by
  have inside : u.length < A.copies.span n := by
    change u.length < A.firstRounds n + 3 + A.secondRounds n + 1
    omega
  simp only [PublicStop.Rule.protocol,P,A.copies.reply_at_copy n normal _ i t u offset inside m]
  by_cases live : (R.valid n (t++u) && R.senderOK n (t++u) m) = true
  · simp only [live,ite_true,Bool.true_and]
    change (A.setup n).replyWire _ _ u m = _
    simp [CopySetup.replyWire,boundary,(read_inject A n i key z).1]
  · simp [Bool.eq_false_iff.mpr live]

omit normal
section Native
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev S := ProtocolGrid.schedule I.wire f

def send (n : ℕ) (key : Index.Keys F n) : Bits ((S I f).setup n).keyWidth :=
  (Equiv.cast (congrArg Bits (ProtocolGrid.keyWidth I.wire f n))).symm (I.send n key)

theorem send_law (n : ℕ) :
    (Index.keys F n).map (send I f n) = PMF.uniformOfFintype (Bits ((S I f).setup n).keyWidth) := by
  let e := Equiv.cast (congrArg Bits (ProtocolGrid.keyWidth I.wire f n))
  change (Index.keys F n).map (e.symm ∘ I.send n) = _
  rw [← PMF.map_comp,I.send_law,PermutationDecoder.map_uniform]

/-- In the full receiver tape, choose every unused coin including the branch
bit, run the pre-key state preparation, then inject the external challenge. -/
theorem native_replay (n : ℕ) (i : Fin ((S I f).copies.count n))
    {M O : Type} (before : Rest (S I f) n i → PMF M)
    (after : M → Tape (S I f) n → PMF O) :
    ((PMF.uniformOfFintype (Tape (S I f) n)).bind fun r =>
      (before (layout (S I f) n i r).2).bind fun m => after m r) =
    ((PMF.uniformOfFintype (Rest (S I f) n i)).bind fun z => (before z).bind fun m =>
      (Index.keys F n).bind fun k => after m (inject (S I f) n i (send I f n k) z)) := by
  rw [replay,← send_law I f n]
  simp only [PMF.bind_map,Function.comp_def]

end Native
end
end OwfCommit.KeyInjection
