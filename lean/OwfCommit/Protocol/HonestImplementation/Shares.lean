import OwfCommit.Protocol.HonestImplementation.Peek

/-! A single flat traversal verifies share consistency over all repetitions. The first repetition determines each share. -/
namespace OwfCommit.HonestImplementationShares

open HonestOpening SharedCommitment TwoPhaseCommitment
open GraphWire (parseVector parseFrame frame)
open WordAlgorithmFields (fields guess)
open HonestImplementationPeek (single)
open private OwfCommit.SharedCommitment.Copies.decodeCopies
  OwfCommit.SharedCommitment.Copies.decodeAt
  OwfCommit.SharedCommitment.Copies.decodeDirect from OwfCommit.Commitment.SharedCommitment
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (C : Copies) (m : ℕ) (t : Transcript) (b : Bool) (v : Fin (C.count m) → Message)

def Sound :=
  ∀ (j : Fin (C.count m)) (t : Transcript) (w : Message) c,
    (C.selectedCode m j).decode t w = some c → c.bit = single w ∧ c.verify (C.primitives m) = true

def localRead (i : Fin (C.count m)) :=
  (C.selectedCode m i).decode (C.readCopy m t i) (v i)

def shareAt (i : Fin (C.componentsPred m+1)) :=
  single (v ((C.pair m).symm (i,0)))

def consistent (i : Fin (C.count m)) :=
  (localRead C m t v i).isSome && (single (v i) == shareAt C m v (C.pair m i).1)

def batch := (parity (List.ofFn (shareAt C m v)) == b) &&
  (List.ofFn (consistent C m t v)).all id

theorem batch_iff : batch C m t b v = true ↔
    parity (List.ofFn (shareAt C m v)) = b ∧ ∀ i,
      (localRead C m t v i).isSome = true ∧ single (v i) = shareAt C m v (C.pair m i).1 := by
  simp [-List.ofFn_succ,batch,consistent]

theorem verified (sound : Sound C m) (ok : ∀ i, (localRead C m t v i).isSome = true) :
    let value := fun i => (localRead C m t v i).get (ok i)
    let copies := fun i j => value ((C.pair m).symm (i,j))
    (Opening.shared (fun i => (copies i 0).bit) copies).verify (C.primitives m) b =
      batch C m t b v := by
  intro value copies
  have good (j) : (value j).bit = single (v j) ∧ (value j).verify (C.primitives m) = true :=
    sound j _ _ _ (Option.some_get (ok j)).symm
  have bits : (fun i => (copies i 0).bit) = shareAt C m v :=
    funext (fun i => (good ((C.pair m).symm (i,0))).1)
  apply Bool.eq_iff_iff.mpr
  rw [Opening.verify,bits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,batch_iff]
  apply and_congr_right
  intro _
  constructor
  · intro a i
    have share := (a (C.pair m i).1 (C.pair m i).2).1
    have eq : copies (C.pair m i).1 (C.pair m i).2 = value i := by simp [copies]
    rw [eq,(good i).1] at share
    exact ⟨ok i,share.trans (congrFun bits _)⟩
  · intro a i j
    let k := (C.pair m).symm (i,j)
    have eq : (C.pair m k).1 = i := by simp [k]
    exact ⟨(good k).1.trans ((a k).2.trans ((congrArg (shareAt C m v) eq).trans (congrFun bits i).symm)),(good k).2⟩

theorem on_fields (sound : Sound C m) (len : t.length = C.count m * C.span m) :
    ((C.decodeCopies m t (fields v)).map (Opening.verify (C.primitives m) b)).getD false =
    batch C m t b v := by
  have hp : parseVector parseFrame (C.count m) (fields v) = some (v,[]) := by
    simpa only [List.append_nil] using GraphWire.parseVector_append frame parseFrame GraphWire.parseFrame_append v []
  unfold OwfCommit.SharedCommitment.Copies.decodeCopies
  rw [ite_eq_right (not_not_intro len),hp]
  by_cases ok : ∀ i, (localRead C m t v i).isSome = true
  · have yes : ∀ i, ((C.selectedCode m i).decode (C.readCopy m t i) (v i)).isSome = true := ok
    simp only [bind,Option.bind,ne_eq,not_true_eq_false,ite_false,dite_eq_left yes,
      Option.map_some,Option.getD_some]
    exact verified C m t b v sound ok
  · have no : ¬ ∀ i, ((C.selectedCode m i).decode (C.readCopy m t i) (v i)).isSome = true := ok
    have bad : batch C m t b v = false := Bool.eq_false_iff.mpr fun h =>
      ok (fun i => ((batch_iff C m t b v).mp h).2 i |>.1)
    simp [no,bad]

theorem malformed (w : Message) (bad : w ≠ fields (guess (C.count m) w)) :
    C.decodeCopies m t w = none := by
  unfold OwfCommit.SharedCommitment.Copies.decodeCopies
  split
  · rfl
  cases e : parseVector parseFrame (C.count m) w with
  | none => rfl
  | some z =>
    obtain ⟨v,r⟩ := z
    by_cases h : r = []
    · subst r
      have a := WordAlgorithmFields.restore e
      have g : guess (C.count m) w = v := by
        funext i
        rw [guess,a,WordAlgorithmFields.nth]
      exact False.elim (bad (g.symm ▸ a.trans (List.append_nil _)))
    · simp [h]

def decision (w : Message) :=
  decide (t.length = C.count m * C.span m) &&
    (w == fields (guess (C.count m) w)) && batch C m t b (guess (C.count m) w)

theorem normal (sound : Sound C m) (mode : C.normal m = true) (w : Message) :
    C.protocol.verify m t b w = decision C m t b w := by
  let f := fun mode => ((C.decodeAt m mode t w).map (Opening.verify (C.primitives m) b)).getD false
  change f (C.normal m) = _
  rw [mode]
  change ((C.decodeCopies m t w).map (Opening.verify (C.primitives m) b)).getD false = _
  unfold decision
  by_cases l : t.length = C.count m * C.span m
  · rw [decide_eq_true l,Bool.true_and]
    by_cases valid : w = fields (guess (C.count m) w)
    · rw [beq_iff_eq.mpr valid,Bool.true_and]
      exact (congrArg (fun v => ((C.decodeCopies m t v).map
        (Opening.verify (C.primitives m) b)).getD false) valid).trans (on_fields C m t b _ sound l)
    · rw [malformed C m t w valid,show (w == fields (guess (C.count m) w)) = false from
        Bool.eq_false_iff.mpr (fun e => valid (beq_iff_eq.mp e))]
      rfl
  · simp [OwfCommit.SharedCommitment.Copies.decodeCopies,l]

theorem direct (mode : C.normal m = false) (w : Message) :
    C.protocol.verify m t b w = ((t == [([b],[])]) && (w == [])) := by
  let f := fun mode => ((C.decodeAt m mode t w).map (Opening.verify (C.primitives m) b)).getD false
  change f (C.normal m) = _
  rw [mode]
  change ((C.decodeDirect m t w).map (Opening.verify (C.primitives m) b)).getD false = _
  rcases t with _|⟨⟨(_|⟨c,(_|⟨d,x⟩)⟩),(_|⟨e,y⟩)⟩,(_|⟨p,r⟩)⟩ <;>
    cases w <;> simp [OwfCommit.SharedCommitment.Copies.decodeDirect,Opening.verify]

end OwfCommit.HonestImplementationShares
