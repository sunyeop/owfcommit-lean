import OwfCommit.Arguments.Provers.PreEdge
import OwfCommit.Binding.NativeTape

/-! Sample the countdown once, then run just its selected prefix with the
native prover and fresh simulator tapes. The external edge is still pending. -/
namespace OwfCommit.NPOnlineSchedule

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open GraphInteraction HamiltonianProtocol PrefixExecution SequentialSoundness
open scoped Classical ENNReal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem uniform_succ_bind {X Y : Type} [Fintype X] [Nonempty X] (k : ℕ)
    (f : (Fin (k+1) → X) → PMF Y) :
    (PMF.uniformOfFintype (Fin (k+1) → X)).bind f =
      (PMF.uniformOfFintype X).bind (fun x =>
        (PMF.uniformOfFintype (Fin k → X)).bind (fun xs => f (Fin.cons x xs))) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => X)
  rw [← PermutationDecoder.map_uniform e, NativeTape.Reader.uniform_pair, PMF.bind_map, PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext x
  rw [PMF.bind_map]
  rfl

/-- Read the bits from the highest repetition down. All tails give fallback. -/
def decode : (k : ℕ) → Bits k → Option ℕ
  | 0, _ => none
  | j+1, tape => if tape 0 then some j else decode j (Fin.tail tape)

theorem decode_lt {k j : ℕ} {tape : Bits k} (h : decode k tape = some j) : j < k := by
  induction k with
  | zero => simp [decode] at h
  | succ k ih =>
    by_cases head : tape 0 = true
    · have eq : k = j := Option.some.inj (by simpa [decode,head] using h)
      exact eq ▸ Nat.lt_succ_self k
    · exact (ih (by simpa [decode,head] using h)).trans (Nat.lt_succ_self k)

/-- Read fresh fair bits only until the first head, with a bounded fallback. -/
def pick : ℕ → PMF (Option ℕ)
  | 0 => PMF.pure none
  | j+1 => (PMF.uniformOfFintype Bool).bind fun head =>
    if head then PMF.pure (some j) else pick j

theorem pick_tape (k : ℕ) :
    (PMF.uniformOfFintype (Bits k)).map (decode k) = pick k := by
  induction k with
  | zero => exact PMF.map_const _ _
  | succ k ih =>
    change (PMF.uniformOfFintype (Bits k)).bind (fun tape => PMF.pure (decode k tape)) = pick k at ih
    change (PMF.uniformOfFintype (Bits (k+1))).bind (fun tape => PMF.pure (decode (k+1) tape)) = _
    rw [uniform_succ_bind, pick]
    apply congrArg (PMF.bind _)
    funext head
    cases head
    · simpa only [decode,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,ite_false] using ih
    · simp only [decode,Fin.cons_zero,ite_true,PMF.bind_const]

theorem pick_supported {k j : ℕ} (h : some j ∈ (pick k).support) : j < k := by
  rw [← pick_tape, PMF.mem_support_map_iff] at h
  obtain ⟨tape,_,decoded⟩ := h
  exact decode_lt decoded

private theorem pick_atom (k : ℕ) (o : Option ℕ) :
    pick (k+1) o = (2 : ℝ≥0∞)⁻¹ * pick k o +
      (2 : ℝ≥0∞)⁻¹ * (PMF.pure (some k)) o := by
  rw [pick, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply,add_comm]

/-- The countdown fallback has exactly one all-tails tape. -/
theorem pick_none (k : ℕ) : pick k none = (2 : ℝ≥0∞)⁻¹ ^ k := by
  induction k with
  | zero => simp [pick]
  | succ k ih => simp [pick_atom,ih,PMF.pure_apply,pow_succ']

/-- Selecting repetition `j` requires every earlier countdown bit to
be tails, followed by a head at `j`. -/
theorem pick_some {k j : ℕ} (before : j < k) : pick k (some j) = (2 : ℝ≥0∞)⁻¹ ^ (k-j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pick_atom]
    by_cases same : j = k
    · subst j
      have zero : pick k (some k) = 0 := not_ne_iff.mp fun ne =>
        (Nat.lt_irrefl k) (pick_supported ((PMF.mem_support_iff _ _).mpr ne))
      simp [zero]
    · have hlt : j < k := by omega
      simp [ih hlt, PMF.pure_apply, same, show k+1-j = (k-j)+1 by omega, pow_succ']

section Stream

variable {σ X : Type} (F : Process σ)

/-- Run the next prior round on the current conditional state. A failed
round returns immediately and consumes no subsequent simulator randomness. -/
def advance : ℕ → ℕ → Option σ → PMF (Option σ)
  | _, 0, prior => PMF.pure prior
  | _, _+1, none => PMF.pure none
  | j, k+1, some s => (F.step j s).bind (advance (j+1) k)

private theorem advance_snoc (j k : ℕ) (o : Option σ) :
    advance F j (k+1) o = (advance F j k o).bind (F.advance (j+k)) := by
  induction k generalizing j o with
  | zero =>
    rcases o with _ | s
    · simp [advance, Process.advance, PMF.pure_bind]
    · simp [advance, Process.advance, PMF.pure_bind, PMF.bind_pure]
  | succ k ih =>
    rcases o with _ | s
    · simp [advance, Process.advance, PMF.pure_bind]
    · rw [advance, advance, PMF.bind_bind]
      apply congrArg (PMF.bind _)
      funext next
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ih (j+1) next

theorem run_stream (k : ℕ) :
    F.run k = F.initial.bind (fun s => advance F 0 k (some s)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Process.run, ih, PMF.bind_bind, advance_snoc, Nat.zero_add]

private def atPick (failed : PMF X) (live : ℕ → σ → PMF X) : Option ℕ → PMF X
  | none => failed
  | some j => (F.run j).bind fun prior => prior.elim failed (live j)

private theorem select_pick (failed : PMF X) (live : ℕ → σ → PMF X) (k : ℕ) :
    SelectedWire.select F failed live k = (pick k).bind (atPick F failed live) := by
  induction k with
  | zero => rw [pick,PMF.pure_bind]; rfl
  | succ k ih =>
    rw [SelectedWire.select,pick,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext head
    cases head <;> simp only [Bool.false_eq_true,ite_true,ite_false,PMF.pure_bind,atPick,ih]
    apply congrArg (PMF.bind _)
    funext o
    cases o <;> rfl

/-- The countdown tape is independent of the evolving prover state.
Only the prefix selected by that tape is run. -/
def select (failed : PMF X) (live : ℕ → σ → PMF X) (k : ℕ) : PMF X :=
  (pick k).bind fun
    | none => failed
    | some j => F.initial.bind fun initial =>
      (advance F 0 j (some initial)).bind fun prior => prior.elim failed (live j)

theorem select_eq (failed : PMF X) (live : ℕ → σ → PMF X) (k : ℕ) :
    select F failed live k = SelectedWire.select F failed live k := by
  rw [select_pick, select]
  apply congrArg (PMF.bind _)
  funext next
  cases next with
  | none => rfl
  | some j => simp only [atPick,run_stream,PMF.bind_bind]

theorem select_tape (failed : PMF X) (live : ℕ → σ → PMF X) (k : ℕ) :
    select F failed live k = (PMF.uniformOfFintype (Bits k)).bind (fun tape =>
      (decode k tape).elim failed (fun j => F.initial.bind fun initial =>
        (advance F 0 j (some initial)).bind (fun prior => prior.elim failed (live j)))) := by
  rw [select, ← pick_tape, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext tape
  simp only [Function.comp_apply]
  cases decode k tape <;> rfl

end Stream

section Receivers

variable {σ : Type} {h : ℕ} (B : Prover σ h) (P : BitProtocol) (n j : ℕ)

/-- Use one private tape per edge and the native send instrument at every
bit exchange on that edge. Tapes after a failed edge remain unused. -/
def commitOnTape : (edges : List (Edge h)) → (Fin edges.length → Bits (P.receiverCoins n)) →
    Commitments h → σ → PMF (Option (Commitments h × σ))
  | [], _, t, s => PMF.pure (some (t,s))
  | e::es, tapes, t, s => (B.bitRounds P n j e t (tapes 0) (P.rounds n) [] s).bind fun
    | none => PMF.pure none
    | some (u,s') => commitOnTape es (Fin.tail tapes) (Function.update t e u) s'

/-- Independent uniform simulator tape blocks for a commitment list. -/
def commit (edges : List (Edge h)) (t : Commitments h) (s : σ) : PMF (Option (Commitments h × σ)) :=
  (PMF.uniformOfFintype (Fin edges.length → Bits (P.receiverCoins n))).bind fun tapes =>
    commitOnTape B P n j edges tapes t s

theorem commit_eq (edges : List (Edge h)) (t : Commitments h) (s : σ) :
    commit B P n j edges t s = B.commitEdges P n j edges t s := by
  induction edges generalizing t s with
  | nil => simp [commit,commitOnTape,Prover.commitEdges,PMF.bind_const]
  | cons e es ih =>
    change (PMF.uniformOfFintype (Fin (es.length+1) → Bits (P.receiverCoins n))).bind _ = _
    rw [uniform_succ_bind, Prover.commitEdges]
    apply congrArg (PMF.bind _)
    funext r
    simp only [commitOnTape,Fin.cons_zero,Fin.tail_cons]
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨u,s'⟩
    · exact PMF.bind_const _ _
    · exact ih _ _

/-- Split the simulator's fixed-width register into disjoint edge tapes. -/
def receiverBlocks (edges width : ℕ) : Bits (edges * width) ≃ (Fin edges → Bits width) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem commit_flat (edges : List (Edge h)) (t : Commitments h) (s : σ) :
    (PMF.uniformOfFintype (Bits (edges.length * P.receiverCoins n))).bind
      (fun tape => commitOnTape B P n j edges (receiverBlocks edges.length (P.receiverCoins n) tape) t s) =
      commit B P n j edges t s := by
  rw [commit, ← PermutationDecoder.map_uniform (receiverBlocks edges.length (P.receiverCoins n)), PMF.bind_map]
  rfl

/-- Complete one prior graph round, with a fresh verifier challenge
that is used only after the simulator commitments. -/
def round (check : Commitments h → Bool → Message → Bool) (s : σ) : PMF (Option σ) :=
  (commit B P n j (edgeOrder h) (fun _ => []) s).bind fun out =>
    (PMF.uniformOfFintype Bool).bind fun challenge => B.openRound check j challenge out

theorem round_eq (check : Commitments h → Bool → Message → Bool) (s : σ) :
    round B P n j check s = B.round P n check j s := by
  rw [round,commit_eq,Prover.round,Prover.commit]

end Receivers

section Native

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)

local notation "Frame" => NPPreEdge.Checkpoint U D A n
local notation "Mem" => U.machines.Memory A n

def process (sample : FalseSample R) : Process Mem where
  initial := (U.machines.sampleRun D WireSoundness.verifier A P n sample).initial
  step j := round (U.machines.prover A P n sample.statement (D.target n sample.statement)) P n j
    (WireSoundness.verifier P n (D.target n sample.statement))

theorem process_eq (sample : FalseSample R) :
    process U D A P n sample = U.machines.sampleRun D WireSoundness.verifier A P n sample := by
  unfold process GraphInteraction.Machines.sampleRun GraphInteraction.Machines.execution Prover.process
  congr 1
  funext j s
  exact round_eq _ _ _ j _ s

/-- On a live choice, simulate just the earlier edges of the selected
repetition and stop before the designated external receiver call. -/
def earlier (sample : FalseSample R) (slot j : ℕ) : Mem → PMF (Option Frame)
  | ⟨d,s⟩ =>
    let G := D.target n sample.statement
    match (edgeOrder G.vertices)[slot]? with
    | none => PMF.pure none
    | some e =>
      (commit (U.circuits A P n sample.statement G d).toProver P n j ((edgeOrder G.vertices).take slot)
        (fun _ => []) s).map (Option.map fun (t,c,ρ) =>
          ⟨sample.statement,sample.falseInstance,G,rfl,j,e,t,d,c,ρ,(edgeOrder G.vertices).drop (slot+1)⟩)

theorem earlier_eq (sample : FalseSample R) (slot j : ℕ) (s : Mem) :
    earlier U D A P n sample slot j s = NPPreEdge.localPrior U D A P n sample slot j s := by
  rcases s with ⟨d,s⟩
  cases hit : (edgeOrder (D.target n sample.statement).vertices)[slot]? with
  | none => simp only [earlier,NPPreEdge.localPrior,hit]
  | some e => simp only [earlier,NPPreEdge.localPrior,hit,commit_eq]

/-- Run the measured generator once and execute only the chosen prefix.
Even on fallback and aborted paths this is the original checkpoint law. -/
def prior (slot : ℕ) : PMF (Option Frame) :=
  (U.generate A n).bind fun sample => select (process U D A P n sample) (PMF.pure none)
    (earlier U D A P n sample slot) (logSquaredRounds n)

theorem prior_eq (slot : ℕ) : prior U D A P n slot = NPPreEdge.prior U D A P n slot := by
  unfold prior NPPreEdge.prior
  apply congrArg (PMF.bind _)
  funext sample
  simp only [select_eq,process_eq]
  congr 1
  funext j s
  exact earlier_eq U D A P n sample slot j s

end Native

section Counts

/-- The earlier-edge simulation is scheduled only when the designated
edge exists. In that case exactly `slot` tapes are reserved. -/
def earlierEdges (h slot : ℕ) : ℕ :=
  if slot < (edgeOrder h).length then ((edgeOrder h).take slot).length else 0

theorem earlierEdges_le (h slot : ℕ) : earlierEdges h slot ≤ (edgeOrder h).length := by
  by_cases hit : slot < (edgeOrder h).length
  · simpa [earlierEdges,hit,List.length_take,Nat.min_eq_left hit.le] using hit.le
  · simp [earlierEdges,hit]

/-- Each surviving prior round has a full graph schedule. The chosen
round has only its earlier-edge tape blocks. -/
def edgeTapes (h slot : ℕ) (choice : Option ℕ) : ℕ :=
  choice.elim 0 (fun j => j * (edgeOrder h).length + earlierEdges h slot)

/-- Every scheduled edge has at most `P.rounds n` sends. -/
def graphSends (P : BitProtocol) (n h slot : ℕ) (choice : Option ℕ) : ℕ :=
  edgeTapes h slot choice * P.rounds n

/-- Reserve the selector bits, one verifier challenge per complete
prior round, and the disjoint receiver tapes from `commit_flat`. -/
def coinSlots (P : BitProtocol) (n h slot k : ℕ) (choice : Option ℕ) : ℕ :=
  k + choice.getD 0 + edgeTapes h slot choice * P.receiverCoins n

/-- Full-round and edge-tape reservations depend only on the explicit
countdown length and the graph size. An abort can end these loops early. -/
theorem prefix_counts {k h slot : ℕ} {choice : Option ℕ} (drawn : choice ∈ (pick k).support) :
    choice.getD 0 ≤ k ∧ edgeTapes h slot choice ≤ k * h^2 := by
  cases choice with
  | none => simp [edgeTapes]
  | some j =>
    have before := pick_supported drawn
    refine ⟨before.le,?_⟩
    have width : (edgeOrder h).length ≤ h^2 := by
      rw [ProtocolCost.edgeOrder_length]
      exact ProtocolCost.card_edges_le h
    calc
      edgeTapes h slot (some j) ≤ j * (edgeOrder h).length + (edgeOrder h).length :=
        Nat.add_le_add_left (earlierEdges_le h slot) _
      _ = (j+1) * (edgeOrder h).length := by rw [Nat.add_mul,one_mul]
      _ ≤ k * h^2 := Nat.mul_le_mul before width

/-- Explicit polynomial resource counts at the native prior length.
The prior answer and final-check call counts each have the same bound
as the number of complete prior rounds. -/
theorem prior_counts (P : BitProtocol) (n h slot : ℕ) {choice : Option ℕ}
    (drawn : choice ∈ (pick (logSquaredRounds n)).support) :
    choice.getD 0 ≤ (n+1)^2 ∧
    graphSends P n h slot choice ≤ (n+1)^2 * h^2 * P.rounds n ∧
    coinSlots P n h slot (logSquaredRounds n) choice ≤ (n+1)^2 * (2 + h^2 * P.receiverCoins n) := by
  obtain ⟨rounds,tapes⟩ := prefix_counts (h := h) (slot := slot) drawn
  have count := logSquaredRounds_le n
  have tapeBound := tapes.trans (Nat.mul_le_mul_right (h^2) count)
  refine ⟨rounds.trans count,Nat.mul_le_mul_right _ tapeBound,?_⟩
  unfold coinSlots
  calc
    _ ≤ (n+1)^2 + (n+1)^2 + ((n+1)^2 * h^2) * P.receiverCoins n :=
      Nat.add_le_add (Nat.add_le_add count (rounds.trans count)) (Nat.mul_le_mul_right _ tapeBound)
    _ = _ := by ring

end Counts

end
end OwfCommit.NPOnlineSchedule
