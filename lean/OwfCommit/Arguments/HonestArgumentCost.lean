import OwfCommit.Arguments.ArgumentTheorem
import OwfCommit.Arguments.Permutations.PermutationTapeMachine
import OwfCommit.Arguments.Permutations.PermutationRankArithmetic
import OwfCommit.Protocol.Traffic.UniformHonestCalendar
import OwfCommit.Protocol.PublicTheorem

/-! Honest graph clocks in the table-operation model with local commitment
and permutation arithmetic clocks. -/

namespace OwfCommit.HonestArgumentCost

open ArgumentReduction ArgumentTheorem HamiltonianProtocol ProtocolCost SequentialSoundness

open private OwfCommit.ArgumentTheorem.publicLength OwfCommit.ArgumentTheorem.privateLength
  from OwfCommit.Arguments.ArgumentTheorem
open private OwfCommit.ProtocolCost.PolynomialBudget.add OwfCommit.ProtocolCost.PolynomialBudget.mul
  from OwfCommit.Model.ProtocolCost

abbrev Polynomial (g : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n, g n ≤ c*(n+1)^k

/-- Worst-case costs of the individual commitment operations, including wire
I/O and frame processing. The remaining permutation cost covers public
factorial constants, quotient counters and permutation-table routing. -/
structure LocalCosts (P : BitProtocol) where
  send : ℕ → ℕ
  reply : ℕ → ℕ
  opening : ℕ → ℕ
  verify : ℕ → ℕ
  permutationArithmetic : ℕ → ℕ
  callsPolynomial : Polynomial (fun n => send n + reply n + opening n + verify n)
  permutationPolynomial : Polynomial permutationArithmetic

variable {K : ReductionModel} {R : Relation} {P : BitProtocol}

def coinCount (P : BitProtocol) : Party → ℕ → ℕ
  | .prover => P.senderCoins
  | .verifier => P.receiverCoins

/-- Sender rank tapes and edge tapes, or the verifier's challenge bit and
edge tapes, across the whole padded graph schedule. -/
def randomBits (D : WitnessPreservingReduction K R) (P : BitProtocol)
    (party : Party) (n : ℕ) (xw : Message × Message) : ℕ :=
  let h := (D.target n xw.1).vertices
  let extra := match party with
    | .prover => n * PermutationTapeMachine.width h
    | .verifier => 1
  logSquaredRounds n * (extra + (edgeOrder h).length * coinCount P party n)

/-- The two parties both reduce the public statement. Only the prover
translates the witness. -/
def setup (D : WitnessPreservingReduction K R) (party : Party) (n : ℕ) (xw : Message × Message) : ℕ :=
  K.graphTime D.program n xw.1 + match party with
  | .prover => K.witnessTime D.program n xw.1 xw.2
  | .verifier => 0

/-- For each start vertex and expansion, visit the entire vertex-pair
table. The accumulated table unions and query pass each visit one row. -/
def reachWork (h steps : ℕ) : ℕ := h + steps * (3*h*h + h)

def reachMetered {h : ℕ} (C : Cycle h) (start : Fin h) : ℕ → Finset (Fin h) × ℕ
  | 0 => ({start}, h)
  | steps+1 =>
    let old := reachMetered C start steps
    (old.1 ∪ Finset.univ.filter (fun v => ∃ u, u ∈ old.1 ∧ adjacent C u v),
      old.2 + (3*h*h + h))

theorem reachMetered_correct {h : ℕ} (C : Cycle h) (start : Fin h) (steps : ℕ) :
    reachMetered C start steps = (reachable C start steps, reachWork h steps) := by
  induction steps with
  | zero => simp [reachMetered, reachable, reachWork]
  | succ steps ih => simp [reachMetered, reachable, ih, reachWork, Nat.succ_mul, Nat.add_assoc]

/-- Degree checks scan every row once. The all-start reachability test
performs `h` expansions for each start, then checks the completed rows. -/
def cycleWork (h : ℕ) : ℕ := 1 + (h+1)^2 + h * reachWork h h + h*h

def cycleMetered {h : ℕ} (C : Cycle h) : Bool × ℕ :=
  let table := Vector.ofFn fun start => (reachMetered C start h).1
  (decide (3 ≤ h ∧ (∀ u, (neighbors C u).card = 2) ∧
    ∀ (u v : Fin h), v ∈ table[u.val]'u.isLt), cycleWork h)

theorem cycleMetered_correct {h : ℕ} (C : Cycle h) :
    cycleMetered C = (validCycle C, cycleWork h) := by
  simp only [cycleMetered, validCycle, Prod.mk.injEq, and_true]
  apply Bool.decide_congr
  simp only [IsCycle, Vector.getElem_ofFn, reachMetered_correct]

/-- Outside per-edge calls, charge the public graph table and vertex fields,
the bounded rank scan, and the all-start check on the verifier branch. -/
def roundWork (C : LocalCosts P) (party : Party) (n h : ℕ) : ℕ :=
  1 + 4*(h+1)^2 + match party with
  | .prover => PermutationTapeMachine.selectionCost h n + 11*(h+1)^4 + C.permutationArithmetic h
  | .verifier => cycleWork h

/-- One send or reply per commitment exchange and one possible opening or
verification per edge. Charge local tape reads and transcript bookkeeping. -/
def sessionWork (C : LocalCosts P) (party : Party) (n : ℕ) : ℕ :=
  coinCount P party n +
    (match party with
      | .prover => P.rounds n * (C.send n + 1) + C.opening n
      | .verifier => P.rounds n * (C.reply n + 1) + C.verify n)

/-- Count the same nested repetition and lexicographic edge loops as the
honest graph protocol, with the local call clock for each party. -/
def clock (D : WitnessPreservingReduction K R) (C : LocalCosts P)
    (party : Party) (n : ℕ) (xw : Message × Message) : ℕ :=
  let h := (D.target n xw.1).vertices
  setup D party n xw + logSquaredRounds n *
    (roundWork C party n h + (edgeOrder h).length * sessionWork C party n)

def clocks (D : WitnessPreservingReduction K R) (C : LocalCosts P) : HonestClocks where
  prover _ n x w := clock D C .prover n (x, w)
  verifier _ n x := clock D C .verifier n (x, [])

private theorem clocks_time (D : WitnessPreservingReduction K R) (C : LocalCosts P)
    (party : Party) (n : ℕ) (xw : Message × Message) :
    (clocks D C).time P party n xw = clock D C party n xw := by
  cases party <;> rfl

private abbrev publicLength := OwfCommit.ArgumentTheorem.publicLength
private abbrev privateLength := OwfCommit.ArgumentTheorem.privateLength
private abbrev size := externalInputSize publicLength privateLength
private abbrev Budget := PolynomialBudget size

private theorem size_parameter (p n x) : n+1 ≤ size p n x := by
  unfold size externalInputSize
  omega

private theorem size_pos (p n x) : 1 ≤ size p n x :=
  (Nat.succ_le_succ (Nat.zero_le _)).trans (size_parameter p n x)

private theorem Budget.mono {f g : Party → ℕ → Message × Message → ℕ}
    (b : Budget g) (le : ∀ p n x, f p n x ≤ g p n x) : Budget f := by
  obtain ⟨c,k,hc⟩ := b
  exact ⟨c,k,fun p n x => (le p n x).trans (hc p n x)⟩

private theorem budget_constant (q : ℕ) : Budget (fun _ _ _ => q) := ⟨q,0,by simp⟩

private theorem budget_parameter (g : ℕ → ℕ) (b : Polynomial g) : Budget (fun _ n _ => g n) := by
  obtain ⟨c,k,hc⟩ := b
  exact ⟨c,k,fun p n x => (hc n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size_parameter p n x) _))⟩

private theorem budget_comp {f : Party → ℕ → Message × Message → ℕ}
    (hf : Budget (fun p n x => f p n x + 1)) {g : ℕ → ℕ} (hg : Polynomial g) :
    Budget (fun p n x => g (f p n x)) := by
  obtain ⟨a,j,ha⟩ := hf
  obtain ⟨b,k,hb⟩ := hg
  refine ⟨b*a^k,j*k,fun p n x => (hb _).trans ?_⟩
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ha p n x) _)).trans_eq ?_
  rw [mul_pow, ← pow_mul, Nat.mul_assoc]

private theorem budget_vertices (D : WitnessPreservingReduction K R) :
    Budget (fun _ n x => (D.target n x.1).vertices) := by
  obtain ⟨c,k,hc⟩ := D.vertexBound
  refine ⟨c,k,fun p n x => (hc n x.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  unfold size externalInputSize publicLength OwfCommit.ArgumentTheorem.publicLength
  omega

private theorem budget_setup (D : WitnessPreservingReduction K R) : Budget (setup D) := by
  obtain ⟨a,i,ha⟩ := D.graphPolynomial
  obtain ⟨b,j,hb⟩ := D.witnessPolynomial
  have graph : Budget (fun _ n x => K.graphTime D.program n x.1) := by
    refine ⟨a,i,fun p n x => (ha n x.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
    unfold size externalInputSize publicLength OwfCommit.ArgumentTheorem.publicLength
    omega
  have witness : Budget (fun p n x => match p with
      | .prover => K.witnessTime D.program n x.1 x.2
      | .verifier => 0) := by
    refine ⟨b,j,fun p n x => ?_⟩
    cases p
    · exact hb n x.1 x.2
    · exact Nat.zero_le _
  exact graph.add size_pos witness

private theorem budget_coin (sender : Polynomial P.senderCoins) (receiver : Polynomial P.receiverCoins) :
    Budget (fun p n _ => coinCount P p n) :=
  Budget.mono ((budget_parameter _ sender).add size_pos (budget_parameter _ receiver))
    (by intro p n x; cases p <;> simp [coinCount])

private theorem budget_repeats : Budget (fun _ n _ => logSquaredRounds n) :=
  budget_parameter _ ⟨1,2,fun n => by simpa using logSquaredRounds_le n⟩

private theorem budget_random (D : WitnessPreservingReduction K R)
    (sender : Polynomial P.senderCoins) (receiver : Polynomial P.receiverCoins) : Budget (randomBits D P) := by
  let h (n : ℕ) (x : Message × Message) := (D.target n x.1).vertices
  have square : Budget (fun _ n x => (h n x)^2) := by
    simpa only [pow_two] using (budget_vertices D).mul (budget_vertices D)
  have rank : Budget (fun _ n x => PermutationTapeMachine.width (h n x)) :=
    square.mono fun _ n x => by
      simpa only [one_mul] using PermutationDecoder.bits_bound (h n x) 1
  have edges : Budget (fun _ n x => (edgeOrder (h n x)).length) :=
    square.mono fun _ n x => (edgeOrder_length _).le.trans (card_edges_le _)
  have parameter := budget_parameter (fun n => n) ⟨1,1,by simp⟩
  have tapes := ((parameter.mul rank).add size_pos (budget_constant 1)).add size_pos
    (edges.mul (budget_coin sender receiver))
  refine Budget.mono (budget_repeats.mul tapes) fun p n x => Nat.mul_le_mul_left _ ?_
  cases p <;> simp [h]

private theorem budget_cycle (D : WitnessPreservingReduction K R) :
    Budget (fun _ n x => cycleWork (D.target n x.1).vertices) := by
  apply budget_comp ((budget_vertices D).add size_pos (budget_constant 1))
  refine ⟨7,4,fun h => ?_⟩
  unfold cycleWork reachWork
  nlinarith only

private theorem budget_round (D : WitnessPreservingReduction K R) (C : LocalCosts P) :
    Budget (fun p n x => roundWork C p n (D.target n x.1).vertices) := by
  let h (n : ℕ) (x : Message × Message) := (D.target n x.1).vertices
  have vertices := (budget_vertices D).add size_pos (budget_constant 1)
  have square : Budget (fun _ n x => (h n x+1)^2) := by
    simpa only [pow_two] using vertices.mul vertices
  have parameter := budget_parameter (fun n => n) ⟨1,1,by simp⟩
  have selection := ((budget_constant 13).mul parameter).mul square
  have digits : Budget (fun _ n x => 11*(h n x+1)^4) := by
    simpa only [show (4 : ℕ) = 2+2 by decide, pow_add] using (budget_constant 11).mul (square.mul square)
  have perm := budget_comp vertices C.permutationPolynomial
  have table := (budget_constant 1).add size_pos ((budget_constant 4).mul square)
  have sum := table.add size_pos (((selection.add size_pos digits).add size_pos perm).add size_pos (budget_cycle D))
  refine Budget.mono sum fun p n x => Nat.add_le_add_left ?_ _
  change (match p with
    | .prover => PermutationTapeMachine.selectionCost (h n x) n + 11*(h n x+1)^4 + C.permutationArithmetic (h n x)
    | .verifier => cycleWork (h n x)) ≤ _
  cases p
  · exact (Nat.add_le_add_right (Nat.add_le_add_right (PermutationTapeMachine.selectionCost_le ..) _) _).trans
      (Nat.le_add_right ..)
  · exact Nat.le_add_left ..

private theorem budget_session (C : LocalCosts P) (rounds : Polynomial P.rounds)
    (sender : Polynomial P.senderCoins) (receiver : Polynomial P.receiverCoins) :
    Budget (fun p n _ => sessionWork C p n) := by
  let calls := budget_parameter _ C.callsPolynomial
  let all := (budget_coin sender receiver).add size_pos
    (((budget_parameter _ rounds).mul (calls.add size_pos (budget_constant 1))).add size_pos calls)
  refine Budget.mono all fun p n x => Nat.add_le_add_left ?_ _
  cases p <;> apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (by omega)
  · omega
  · exact Nat.mul_le_mul_left _ (by omega)
  · omega

private theorem include_tape {D : WitnessPreservingReduction K R} {f} (hf : Budget f) :
    PolynomialBudget (honestInputSize publicLength privateLength (randomBits D P)) f := by
  obtain ⟨c,k,hc⟩ := hf
  exact ⟨c,k,fun p n x => (hc p n x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right ..) _))⟩

/-- The outer clock, its tape length, and its graph and witness costs are
determined by the compiled reduction and public protocol schedule. -/
def accounting (D : WitnessPreservingReduction K R) (C : LocalCosts P)
    (rounds : Polynomial P.rounds) (sender : Polynomial P.senderCoins) (receiver : Polynomial P.receiverCoins) :
    HonestAccounting D P (clocks D C) where
  tapes := randomBits D P
  tapeBound := budget_random D sender receiver
  operations := {
    setup := setup D
    roundOverhead := fun p n x => roundWork C p n (D.target n x.1).vertices
    session := fun p n _ => sessionWork C p n
    verticesPolynomial := include_tape (budget_vertices D)
    setupPolynomial := include_tape (budget_setup D)
    roundPolynomial := include_tape (budget_round D C)
    sessionPolynomial := include_tape (budget_session C rounds sender receiver)
    accounting := fun p n x => (clocks_time D C p n x).le }

private theorem protocol_rounds_and_coins_polynomial {F : NativeTargetHash.Family} {d : ℕ → ℕ}
    (W : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (hash : Polynomial F.input) (image : Polynomial d) :
    Polynomial (PublicTheorem.protocol W f).rounds ∧
      Polynomial (PublicTheorem.protocol W f).senderCoins := by
  obtain ⟨a,k,h⟩ := HonestTapeCost.protocolPolynomial W f (ExchangeGrammar.rule W f) hash image
  exact ⟨⟨a,k,fun n => (Nat.le_add_left ..).trans (h n)⟩,
    ⟨a,k,fun n => (Nat.le_add_right ..).trans (h n)⟩⟩

noncomputable def protocolAccounting {F : NativeTargetHash.Family} {d : ℕ → ℕ} (W : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
    (D : WitnessPreservingReduction K R) (C : LocalCosts (PublicTheorem.protocol W f))
    (hash : Polynomial F.input) (image : Polynomial d) (key : Polynomial W.width) :
    HonestAccounting D (PublicTheorem.protocol W f) (clocks D C) := by
  exact accounting D C (protocol_rounds_and_coins_polynomial W f hash image).1 (protocol_rounds_and_coins_polynomial W f hash image).2
    (UniformHonestCalendar.receiverTapePolynomial W f (ExchangeGrammar.rule W f) hash image key)

end OwfCommit.HonestArgumentCost
