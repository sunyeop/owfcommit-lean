import OwfCommit.Recording.ParentCircuit.Plan
import OwfCommit.Extraction.JobIntervals.Space

/-! A bound on the retained transcript and mask words, valid for every
output history of the generated controller, including unreachable ones. -/
namespace OwfCommit.ParentCircuit

open ClassicalInteraction InteractiveHashing
open SenderMachine (Program observer)
open WordAlgorithmTrace (record)
open ResponseSamplerOption (encode)
open SourceJob (exchange)
open HonestSuffixCode (point)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (A : Program) (n k : ℕ) (rule : PublicStop.Rule) (P : BitProtocol)

def cost (A : Program) (n k : ℕ) := 24 * ((observer A).fuel n + k + 1)

include P in
theorem growth (j : ℕ) (l : Schedule) {width : ℕ} (room : Ready l width)
    (i : ℕ) (hi : i < l.length) (q : Cursor) (h : List (Bits k)) :
    (encode point ((row A n k rule j l i q).output h)).length ≤
      (encode point q).length + cost A n width := by
  let a := slot l i
  let x := (HonestSuffixCoins.draw (SenderMachine.width A n) k a.2).output (h.take 1)
  let word := encodeRow a.1 x
  let u := (exchange A n k rule (j+2*i) word q).output ((h.drop 1).take 1)
  have first := SourceJobSpace.posted A n k rule P (j+2*i) word q ((h.drop 1).take 1)
  have last := SourceJobSpace.posted A n k rule P (j+2*i+1) [] u ((h.drop 1).drop 1)
  have len : word.length = a.1+(a.2+1) := by simp [word,encodeRow]
  have avail : a.1+a.2 ≤ width := room_slot room hi
  apply last.trans
  change (encode point u).length ≤ _ at first
  simp only [cost,List.length_nil]
  omega

include P in
theorem walk_size (j : ℕ) (l : Schedule) {width : ℕ} (room : Ready l width) (q : Cursor) (h : List (Bits k)) :
    (encode point ((walk A n k rule j l q).output h)).length ≤
      (encode point q).length + l.length * cost A n width :=
  SourceJobSpace.limit q 3 (row A n k rule j l) l.length _ (growth A n k rule P j l room)
    l.length le_rfl h

include P in
theorem mask_size (z : ℕ) (q : Cursor) (h : List (Bits k)) {r : Report}
    (eq : (mask A n k z q).output h = some r) :
    (record r.1).length + r.2.1.length + r.2.2.length ≤
      (encode point q).length + 2*(observer A).fuel n := by
  rcases q with _ | ⟨t,c⟩
  · contradiction
  change attach t ((SenderCircuitPlan.send A n k z t c).output h) = some r at eq
  cases e : (SenderCircuitPlan.send A n k z t c).output h with
  | none => rw [e] at eq; contradiction
  | some mc =>
    rcases mc with ⟨m,c'⟩
    obtain ⟨M,U⟩ := SenderCircuitPlan.lengths A n k P z t c h e
    rw [e] at eq
    change some (t,m,c') = some r at eq
    cases Option.some.inj eq
    simp only [encode,point,List.length_append,GraphWire.frame_length,List.length_cons]
    omega

include P in
theorem execute_size (j z : ℕ) (l : Schedule) {width : ℕ} (room : Ready l width) (q : Cursor)
    (h : List (Bits k)) {r : Report} (eq : (execute A n k rule j z l q).output h = some r) :
    (record r.1).length + r.2.1.length + r.2.2.length ≤
      (encode point q).length + l.length * cost A n width + 2*(observer A).fuel n := by
  have W := walk_size A n k rule P j l room q (h.take (l.length*3))
  exact (mask_size A n k P z _ (h.drop (l.length*3)) eq).trans (Nat.add_le_add_right W _)

end
end OwfCommit.ParentCircuit
