import OwfCommit.Extraction.JobIntervals.Basic

/-! History growth through a prefix of whole jobs, including arbitrary
faulty sender reports and the absorbing failure branch. -/
namespace OwfCommit.SourceJobSpace

open ClassicalInteraction InteractiveHashing
open MeasuredProgramPlan (Plan)
open SenderMachine (Program observer memory)
open WordAlgorithmTrace (record body_append body_cons body_nil)
open ResponseSamplerOption (encode)
open ResponseSamplerLoop (loop)
open HonestSuffixCode (point)
open SourceJob (exchange act tick rows block relay)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev Cursor := SourceJob.State

theorem limit {d k : ℕ} (q : Cursor) (t : ℕ) (next : ℕ → Cursor → Plan Cursor d k)
    (count cost : ℕ) (growth : ∀ i, i < count → ∀ u h,
      (encode point ((next i u).output h)).length ≤ (encode point u).length + cost)
    (i : ℕ) (hi : i ≤ count) (h : List (Bits k)) :
    (encode point ((loop q t next i).output h)).length ≤
      (encode point q).length + count * cost := by
  suffices H : ∀ j, j ≤ count → ∀ hist,
      (encode point ((loop q t next j).output hist)).length ≤
        (encode point q).length + j * cost from
    (H i hi h).trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hi))
  intro j
  induction j with
  | zero => intro _ _; simp [loop,ResponseSamplerLocal.constant]
  | succ j ih =>
    intro hj hist
    rw [loop,Nat.succ_mul j cost,← Nat.add_assoc]
    exact (growth j hj _ _).trans
      (Nat.add_le_add_right (ih (by omega) (hist.take (j*t))) _)

variable (A : Program) (n k : ℕ) (rule : PublicStop.Rule) (P : BitProtocol)

def charge (A : Program) (n m w : ℕ) :=
  24 * ((observer A).fuel n + m + w + 1)

include P in
theorem posted (j : ℕ) (word : Message) (q : Cursor) (h : List (Bits k)) :
    (encode point ((exchange A n k rule j word q).output h)).length ≤
      (encode point q).length + 4 * word.length + 5 * (observer A).fuel n + 8 := by
  rcases q with _ | ⟨t,c⟩
  · change 1 ≤ 1 + _ + _ + 8
    omega
  change (encode point (relay rule n t word ((SenderCircuitPlan.send A n k j t c).output h))).length ≤ _
  cases e : (SenderCircuitPlan.send A n k j t c).output h with
  | none => change 1 ≤ _; omega
  | some z =>
    rcases z with ⟨m,u⟩
    obtain ⟨M,U⟩ := SenderCircuitPlan.lengths A n k P j t c h e
    let reply := if rule.valid n t && rule.senderOK n t m then word else []
    have le : reply.length ≤ word.length := by unfold reply; split <;> simp
    change (encode point (if rule.valid n (t ++ [(m,reply)]) then
      some (t ++ [(m,reply)],u) else none)).length ≤ _
    split
    · simp only [encode,point,record,WordAlgorithmPair.pack_len,List.length_append,
        GraphWire.frame_length,body_append,body_cons,body_nil,List.length_cons,List.length_nil]
      omega
    · change 1 ≤ _; omega

include P in
theorem cost (j m w i : ℕ) (hi : i < m) (q : Cursor) (h : List (Bits k)) :
    (encode point ((tick A n k rule j m w 0 i q).output h)).length ≤
      (encode point q).length + charge A n m w := by
  let c := w+(m-(i+1))
  let x := (HonestSuffixCoins.draw (SenderMachine.width A n) k c).output (h.take 1)
  let word := encodeRow (0+i) x
  let u := (exchange A n k rule (j+2*i) word q).output ((h.drop 1).take 1)
  have first := posted A n k rule P (j+2*i) word q ((h.drop 1).take 1)
  have last := posted A n k rule P (j+2*i+1) [] u ((h.drop 1).drop 1)
  have len : word.length = i+(c+1) := by simp [word,encodeRow]
  apply last.trans
  change (encode point u).length ≤ _ at first
  simp only [charge,List.length_nil]
  dsimp only [c] at len
  omega

include P in
theorem span (j m w : ℕ) (q : Cursor) (h : List (Bits k)) :
    (encode point ((rows A n k rule j m w 0 q).output h)).length ≤
      (encode point q).length + m * charge A n m w :=
  limit q 3 _ m _ (cost A n k rule P j m w) m le_rfl h

end
end OwfCommit.SourceJobSpace
