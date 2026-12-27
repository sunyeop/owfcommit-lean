import OwfCommit.Circuits.Frontier.HonestGraph

/-!
# Worst-case cost of the measured graph interaction

The whole replay's input and output lengths control every packet of the
online execution. The output includes every transcript, which also bounds
the intermediate histories without assuming a cap on malformed messages.
-/

namespace OwfCommit.FrontierCircuit.Honest.ArgumentCode

open ArgumentReduction (Relation)
open UniformDirectedCompiler (Compiler)
open CircuitHonest (Trial Translation Repetitions Coins Send Respond Check
  wire play play_answer)
open CircuitHonest.Edges (edge logs tapes)
open HamiltonianProtocol
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmFields (fields fields_eq)
open WordAlgorithmTrace (record)
open WordAlgorithmPair (pack_len)
open WordAlgorithmGather (size_record size_cat)
open HonestImplementationWire (encode)
open MatrixGuess (entries)
open SequentialSoundness (logSquaredRounds)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 2400

variable {P : BitProtocol} {R : Relation} {D : Compiler R}

private theorem amounts {m : ℕ} (w : Fin m → Message) :
    m ≤ (fields w).length ∧ ∀ i, (w i).length ≤ (fields w).length := by
  rw [fields_eq,← WordAlgorithmGather.flat,WordAlgorithmGather.measure]
  simp only [GraphWire.frame_length]
  constructor
  · calc
      _ = ∑ _ : Fin m, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.succ_le_succ (Nat.zero_le _)
  · intro i
    apply le_trans _ (Finset.single_le_sum (f := fun j => 2*(w j).length + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega

private theorem log_bound {m : ℕ} (t : Commitments m) (i : Fin (entries m)) :
    (record (t (edge i))).length ≤ (logs t).length := by
  open WordAlgorithmSequence in
    rw [logs,serial_size,total_ofFn]
  apply le_trans _ (Nat.le_succ _)
  apply le_trans _ (Finset.single_le_sum
    (f := fun j => WordAlgorithmSequence.cost record (t (edge j)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  unfold WordAlgorithmSequence.cost
  omega

private theorem tape_bound {m k : ℕ} (s : Edge m → Bits k) :
    entries m ≤ (tapes s).length ∧ ∀ _ : Fin (entries m), k ≤ (tapes s).length := by
  unfold tapes
  have h := amounts (fun i => List.ofFn (s (edge i)))
  simpa only [List.length_ofFn] using h

private theorem growth (z : Trial P) (k : ℕ) :
    (record (z.trace k)).length + (P.send z.n z.bit z.sender (z.trace k)).length + 1 ≤
      (record (z.trace (k+1))).length := by
  let w := P.send z.n z.bit z.sender (z.trace k)
  let l := [(w,P.reply z.n z.receiver (z.trace k) w)]
  have a := size_cat (z.trace k) l
  have b := size_record l
  simp only [l,WordAlgorithmTrace.body_cons,List.length_append,GraphWire.frame_length] at b
  rw [Trial.trace_next]
  change _ + w.length + 1 ≤ (record (z.trace k ++ l)).length
  unfold l at a ⊢
  omega

private theorem available (z : Trial P) (j : Fin (P.rounds z.n)) :
    (record (z.trace j.val)).length + (P.send z.n z.bit z.sender (z.trace j.val)).length + 1 ≤
      (record z.history).length := by
  have h : Monotone fun k => (record (z.trace k)).length := by
    apply monotone_nat_of_le_succ
    intro i
    have := growth z i
    omega
  exact (growth z j.val).trans (h j.isLt)

variable (z : Translation D)
    (a : Coins P z.n (D.toBinary.toReduction.target z.n z.x).vertices)

abbrev Position (z : Translation D) :=
  Fin (entries (D.toBinary.toReduction.target z.n z.x).vertices)

def first (i : Position z) (j : Fin (P.rounds z.n)) : Send P D :=
  ⟨z.n,z.x,a.rank,i,a.sender (edge i),(one z a i).trace j.val⟩

def second (i : Position z) (j : Fin (P.rounds z.n)) : Query P :=
  .reply z.n (a.receiver (edge i)) ((one z a i).trace j.val) (first z a i j).output

def finalMessage : Respond P D :=
  ⟨z,a.rank,a.sender,(play z a).commitments,a.challenge⟩

def decision : Check D :=
  ⟨z.n,z.x,(play z a).commitments,a.challenge,(finalMessage z a).output⟩

def extent :=
  z.n + z.x.length + z.w.length + a.input.length + (wire (play z a)).length + 1

private theorem edge_sizes (i : Position z) (j : Fin (P.rounds z.n)) :
    (first z a i j).input.length ≤ 12 * extent z a ∧
    (second z a i j).input.length ≤ 12 * extent z a := by
  have le : (record ((one z a i).trace j.val)).length +
      (first z a i j).output.length + 1 ≤ (record ((one z a i).history)).length :=
    available (one z a i) j
  have lg : (record ((one z a i).history)).length ≤ (logs (play z a).commitments).length :=
    log_bound (play z a).commitments i
  have s := (tape_bound a.sender).2 i
  have r := (tape_bound a.receiver).2 i
  have u := i.isLt.trans_le (tape_bound a.sender).1
  let w := (first z a i j).output
  change _ + w.length + 1 ≤ _ at le
  change _ ∧ (encode z.n ((one z a i).trace j.val) false (List.ofFn (a.receiver (edge i))) w).length ≤ _
  simp only [first,Send.input,encode,extent,Coins.input,wire,
    pack_len,List.length_append,GraphWire.frame_length,List.length_ofFn,List.length_cons]
  omega

private theorem final_sizes :
    (finalMessage z a).input.length ≤ 12 * extent z a ∧
    (decision z a).input.length ≤ 12 * extent z a := by
  have eq : (finalMessage z a).output = WireSoundness.encodeAnswer (play z a).response :=
    play_answer z a
  unfold decision Check.input
  rw [eq]
  simp only [finalMessage,Respond.input,extent,Coins.input,wire,
    pack_len,List.length_append,GraphWire.frame_length,List.length_ofFn,List.length_cons]
  omega

structure Rates where
  send : ℕ → ℕ
  reply : ℕ → ℕ
  respond : ℕ → ℕ
  verify : ℕ → ℕ

variable (p : Rates)

def pulseCost (i : Position z) (j : Fin (P.rounds z.n)) :=
  p.send (first z a i j).input.length + p.reply (second z a i j).input.length

def roundCost :=
  (∑ i, ∑ j, pulseCost z a p i j) +
    (p.respond (finalMessage z a).input.length + p.verify (decision z a).input.length)

def subtotal (q : Repetitions P D) :=
  ∑ i, roundCost q.sample (q.coins i) p

def room (q : Repetitions P D) :=
  q.input.length + q.output.length + P.rounds q.sample.n + 1

private theorem round_room (q : Repetitions P D) :
    logSquaredRounds q.sample.n ≤ room q ∧
    ∀ i, extent q.sample (q.coins i) ≤ room q := by
  have x := amounts fun i => (q.coins i).input
  have y := amounts fun i => wire (play q.sample (q.coins i))
  unfold room
  rw [← q.output_eq]
  simp only [Repetitions.input,pack_len,List.length_append,GraphWire.frame_length]
  refine ⟨by omega,fun i => ?_⟩
  have := x.2 i
  have := y.2 i
  unfold extent
  omega

private theorem cap_sum {k b t : ℕ} (v : Fin k → ℕ) (le : k ≤ b) (h : ∀ i, v i ≤ t) :
    ∑ i, v i ≤ b*t := by
  calc
    _ ≤ ∑ _ : Fin k, t := Finset.sum_le_sum fun i _ => h i
    _ = k*t := by simp
    _ ≤ b*t := Nat.mul_le_mul_right t le

private theorem subtotal_bound (q : Repetitions P D) (c : ℕ)
    (h : ∀ k, k ≤ 12*room q → p.send k + p.reply k + p.respond k + p.verify k ≤ c) :
    subtotal p q ≤ room q * (room q * (room q * (c+c)) + (c+c)) := by
  obtain ⟨r,u⟩ := round_room q
  apply cap_sum _ r
  intro i
  have fit := u i
  have e : entries (D.toBinary.toReduction.target q.sample.n q.sample.x).vertices ≤ room q := by
    apply (tape_bound (q.coins i).sender).1.trans
    apply le_trans _ fit
    simp only [extent,Coins.input,List.length_append,GraphWire.frame_length]
    omega
  apply Nat.add_le_add
  · apply cap_sum _ e
    intro j
    apply cap_sum _ (show P.rounds q.sample.n ≤ room q by unfold room; omega)
    intro k
    obtain ⟨s,t⟩ := edge_sizes q.sample (q.coins i) j k
    have a₁ := h _ (s.trans (Nat.mul_le_mul_left _ fit))
    have a₂ := h _ (t.trans (Nat.mul_le_mul_left _ fit))
    unfold pulseCost
    omega
  · obtain ⟨s,t⟩ := final_sizes q.sample (q.coins i)
    have a₁ := h _ (s.trans (Nat.mul_le_mul_left _ fit))
    have a₂ := h _ (t.trans (Nat.mul_le_mul_left _ fit))
    omega

theorem cost_bound (w : Poly (Repetitions.size (P := P) (D := D)) room)
    (g : Poly id (fun k => p.send k + p.reply k + p.respond k + p.verify k)) :
    Poly (Repetitions.size (P := P) (D := D)) (subtotal p) := by
  obtain ⟨c,k,h⟩ := g
  have b := (const _ c).mul ((((const _ 12).mul w).add (const _ 1)).pow k)
  have a := b.add b
  apply (w.mul ((w.mul (w.mul a)).add a)).mono
  intro q
  apply subtotal_bound
  intro l hl
  exact (h l).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _))

end
end OwfCommit.FrontierCircuit.Honest.ArgumentCode
