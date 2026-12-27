import OwfCommit.Extraction.HonestSuffix.Basic
import OwfCommit.Extraction.HonestSuffix.Code

/-! Space is charged only to the rows already completed by this
controller. Each surviving pivot appends exactly two messages to the
wire history and replaces its control with a bounded observer string. -/
namespace OwfCommit.HonestSuffixSpace

open ClassicalInteraction InteractiveHashing
open HonestSuffixBit (Sent relay single answer exchange after)
open HonestSuffixLoop (State emit tick act)
open HonestSuffixCode (Point point cell)
open HonestSuffix (stage)
open SenderMachine (Program observer)
open WordAlgorithmTrace (record body item body_append body_cons body_nil)
open ResponseSamplerOption (encode)
open ResponseSamplerLoop (atTick)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (guard : Transcript → Bool)

theorem posted (t : Transcript) (word : Message) (shape : Message → Bool)
    (a : Option (Sent Message)) {m : Message} {q : Point}
    (h : relay guard t word shape a = some (m,q)) :
    a = some (m,q.2) ∧ q.1 = t ++ [(m,word)] ∧ shape m = true := by
  rcases a with _ | ⟨v,c⟩
  · contradiction
  simp only [relay,Option.bind_some] at h
  split at h
  · rename_i H
    cases Option.some.inj h
    exact ⟨rfl,rfl,(Bool.and_eq_true_iff.mp H).1⟩
  · contradiction

theorem accepted {x : Option (Message × Point)} {b : Bool} {u : Point}
    (h : answer x = some (b,u)) : x = some ([b],u) := by
  rcases x with _ | ⟨_ | ⟨a,_ | ⟨_,_⟩⟩,v⟩ <;> try contradiction
  change some (a,v) = some (b,u) at h
  cases Option.some.inj h
  rfl

variable (A : Program) (n k offset : ℕ)

theorem exchanges (P : BitProtocol) (pos : ℕ) (q : Point) (row : Message) (h : List (Bits k))
    {b : Bool} {u : Point}
    (ok : (stage A n k guard offset pos q row).output h = some (b,u)) :
    u.1 = (q.1 ++ [([],row)]) ++ [([b],[])] ∧ u.2.length ≤ (observer A).fuel n := by
  let S := SenderCircuitPlan.send A n k
  let j := offset+2*pos
  let result := (exchange S guard j q row List.isEmpty).output (h.take 1)
  change answer ((after S guard j result).output (h.drop 1)) = some (b,u) at ok
  cases hr : result with
  | none => rw [hr] at ok; contradiction
  | some z =>
    rcases z with ⟨m,r⟩
    rw [hr] at ok
    have first := posted guard q.1 row List.isEmpty ((S j q.1 q.2).output (h.take 1)) hr
    have empty : m = [] := List.isEmpty_iff.mp first.2.2
    have last := posted guard r.1 [] single ((S (j+1) r.1 r.2).output (h.drop 1)) (accepted ok)
    refine ⟨last.2.1.trans ?_,(SenderCircuitPlan.lengths A n k P _ _ _ _ last.1).2⟩
    rw [first.2.1,empty]

def charge (A : Program) (n m w pos : ℕ) := 6 * (pos+w+m) + 22 + (observer A).fuel n

theorem changeSize (q u : Point) (row : Message) (b : Bool)
    (eq : u.1 = (q.1 ++ [([],row)]) ++ [([b],[])]) :
    (point u).length + q.2.length = (point q).length + 4*row.length + 16 + u.2.length := by
  simp only [point,eq,record,WordAlgorithmPair.pack_len,List.length_append,GraphWire.frame_length,
    body_append,body_cons,body_nil,List.length_cons,List.length_nil]
  omega

theorem cost (P : BitProtocol) (m w pos i : ℕ) (hi : i < m)
    (s : State Point) (h : List (Bits k)) :
    (encode cell ((tick (stage A n k guard offset) m w pos i s).output h)).length ≤
      (encode cell s).length + charge A n m w pos := by
  rcases s with _ | ⟨prior,q⟩
  · exact Nat.le_add_right _ _
  let c := w+(m-(i+1))
  let x := (HonestSuffixCoins.draw (SenderMachine.width A n) k c).output (h.take 1)
  let row := encodeRow (pos+i) x
  let y := (stage A n k guard offset (pos+i) q row).output (h.drop 1)
  change (encode cell (emit prior x y)).length ≤ _
  cases e : y with
  | none =>
    simp only [emit,Option.map_none,encode,List.length_cons,List.length_nil]
    omega
  | some z =>
    rcases z with ⟨b,u⟩
    obtain ⟨eq,le⟩ := exchanges guard A n k offset P (pos+i) q row (h.drop 1) e
    have grow := changeSize q u row b eq
    have len : row.length = pos+i+(c+1) := by simp [row,encodeRow]
    simp only [emit,Option.map_some,encode,cell,List.length_cons,List.length_append,
      GraphWire.frame_length,List.length_ofFn,List.length_nil,charge]
    dsimp only [c] at len ⊢
    omega

theorem limit (P : BitProtocol) (m w pos : ℕ) (q : Point) (h : List (Bits k))
    (j : ℕ) (le : j ≤ m) :
    (encode cell (atTick (some ([],q)) 3 (tick (stage A n k guard offset) m w pos) h j)).length ≤
      (encode cell (some ([],q))).length + j * charge A n m w pos := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ResponseSamplerLoop.update,Nat.succ_mul,← Nat.add_assoc]
    exact (cost guard A n k offset P m w pos j le _ _).trans
      (Nat.add_le_add_right (ih (by omega)) _)

end
end OwfCommit.HonestSuffixSpace
