import OwfCommit.Simulation.CanonicalSimulator

/-! An observationally unchanged verifier can carry additional zero Kraus
entries. The native tape dilation retains them in its syntactic workspace. -/
namespace OwfCommit.VerifierScope

open Matrix ClassicalInteraction SimulatorCost GuessCircuitCost VerifiedSimulation
open HamiltonianProtocol SequentialSoundness InstrumentComposition MatrixSessionHybrid
open SZKSimulatorDilation SZKSimulatorBackend
open scoped Classical ComplexOrder BigOperators

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open private OwfCommit.TranscriptInstrument.tree OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.taped from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredFull OwfCommit.VerifiedSimulation.Replies.measuredCycle
  from OwfCommit.Simulation.VerifiedSimulation
open private OwfCommit.SimulatorTapeRealization.conditional from OwfCommit.Simulation.SimulatorTapeRealization

def protocol : BitProtocol where
  rounds _ := 0
  senderCoins _ := 0
  receiverCoins _ := 0
  send _ _ _ _ := []
  reply _ _ _ _ := []
  openBit _ _ _ _ := []
  verify _ _ _ _ := true

/-- Add arbitrary zero Kraus operators to the identity channel. -/
def paddedIdentity (d k : ℕ) : Instrument Unit d where
  rank _ := k+1
  kraus _ i := if i = 0 then 1 else 0
  complete := by
    simp only [Fintype.sum_unique, apply_ite (·ᴴ), conjTranspose_one, conjTranspose_zero]
    simp [mul_ite]

theorem paddedIdentity_branch (d k r : ℕ) (ρ : JointOperator d r) :
    (paddedIdentity d k).branch () ρ = ρ := by
  unfold Instrument.branch paddedIdentity
  rw [Finset.sum_eq_single (0 : Fin (k+1))]
  · simp only [ite_true]
    have id : extendReference d r (1 : Operator d) = 1 := Matrix.one_kronecker_one
    rw [id, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · intro i _ ne
    simp [ne]
  · simp

private def abort (d : ℕ) : Instrument (Option Bool) d where
  rank := fun c => if c.isNone then 1 else 0
  kraus := fun _ _ => 1
  complete := by
    rw [Fintype.sum_option]
    simp

private def logic (k : ℕ) (P : BitProtocol) (n h d : ℕ) : WireLogic P n h d where
  pre := {
    History := Unit
    start := ()
    step := fun _ _ => ⟨∅, fun _ _ => sample (PMF.pure none) d⟩
    advance := fun _ _ _ => ()
    challenge := fun _ => abort d }
  commitments := fun _ _ => []
  deliver := fun _ _ => paddedIdentity d k
  abortView := fun _ => paddedIdentity d k

def native (extra : ℕ → ℕ) : NativePrograms where
  Verifier := Unit
  round _ P n h _ d _ := logic (extra n) P n h d

/-- Neither response delivery nor abort has any observable dependence on
the extra Kraus labels, even on inputs entangled with a reference. -/
theorem native_final_same (extra : ℕ → ℕ) (P : BitProtocol) (J : Round) (message : Message)
    {r : ℕ} (ρ : JointOperator J.d r) :
    (((native extra).round () P J.n J.h J.graph J.d J.i).deliver () message).branch () ρ = ρ ∧
    (((native extra).round () P J.n J.h J.graph J.d J.i).abortView ()).branch () ρ = ρ := by
  exact ⟨paddedIdentity_branch .., paddedIdentity_branch ..⟩

private theorem rank_then {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (I : Instrument X d) (J : X → Instrument Y d) (b : Y) :
    (thenBranch I J).rank b = ∑ x, I.rank x * (J x).rank b := by
  simp [thenBranch, Fintype.card_sigma]

private theorem rank_mix_of_const {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} (μ : PMF X)
    (J : X → Instrument Y d) (b : Y) (k : ℕ) (known : ∀ x, (J x).rank b = k) :
    (mix μ J).rank b = Fintype.card X * k := by
  simp [mix, rank_then, sample, known]

private theorem mark_rank {d : ℕ} (I : Instrument Unit d) (a b : Bool) :
    (InstrumentComposition.mark a I).rank b = I.rank () := by
  simp [InstrumentComposition.mark, rank_then, sample]

private theorem reply_rank (k n h d : ℕ) (G : Graph h) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : MatrixGuess.CycleTapes protocol n C)
    (hist : (logic k protocol n h d).pre.Context) (b : Bool) :
    (OwfCommit.VerifiedSimulation.Replies.measuredReply ((logic k protocol n h d).replies G)
      guess C tapes hist).rank b = k+1 := by
  cases hh : hist.2 <;> cases guess <;>
    simp [OwfCommit.VerifiedSimulation.Replies.measuredReply, hh, rank_then,
      mark_rank, WireLogic.replies, logic, abort, paddedIdentity]

private theorem zero_tree_rank {n m d : ℕ} {Hist : Type} (D : Plan protocol n m d 1 Hist)
    (bits : Fin m → Bool) (indices : List (Fin m)) (hist : Hist) (finish : Hist → Instrument Bool d)
    (b : Bool) (k : ℕ) (known : ∀ hist, (finish hist).rank b = k) :
    (TranscriptInstrument.compile D bits indices hist finish).rank b = k := by
  unfold TranscriptInstrument.compile
  induction indices generalizing hist with
  | nil => exact known hist
  | cons i rest ih =>
    rw [OwfCommit.TranscriptInstrument.tree]
    unfold OwfCommit.TranscriptInstrument.session
    split
    · exact ih _
    · let K := OwfCommit.TranscriptInstrument.tree D.step D.advance D.retained bits rest (D.advance i hist ()) finish
      change (mix (PMF.uniformOfFintype (Bits (protocol.senderCoins n))) (fun _ => K)).rank b = k
      rw [rank_mix_of_const _ _ b k (fun _ => ih _)]
      simp [protocol]

private theorem trial_rank (k n h d : ℕ) (G : Graph h) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : MatrixGuess.CycleTapes protocol n C) (input : Graph h) (b : Bool) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial ((logic k protocol n h d).replies G)
      guess C tapes input).rank b = k+1 := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial
  exact zero_tree_rank _ _ _ _ _ b _ (fun hist => reply_rank k n h d G guess C tapes hist b)

private theorem conditional_rank (k n h d : ℕ) (G : Graph h) (guess : Bool) (π : Relabeling h) (b : Bool) :
    (OwfCommit.SimulatorTapeRealization.conditional ((logic k protocol n h d).replies G) G guess π).rank b = k+1 := by
  cases guess <;> simp only [OwfCommit.SimulatorTapeRealization.conditional, Bool.false_eq_true, ite_false, ite_true,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle, OwfCommit.VerifiedSimulation.Replies.measuredFull] <;>
    rw [rank_mix_of_const _ _ _ (k+1) (fun _ => trial_rank ..)] <;>
    simp [MatrixGuess.TapeVector, protocol]

theorem tape_rank (extra : ℕ → ℕ) (J : Round) (b : Bool) :
    (tapeInstrument (A := native extra) (P := protocol) () J).rank b =
      2 * (2^(J.n * PermutationTapeMachine.width J.h) * (extra J.n+1)) := by
  unfold tapeInstrument SimulatorTapeRealization.instrument
  let R := (logic (extra J.n) protocol J.n J.h J.d).replies J.graph
  let μ := PMF.uniformOfFintype (Bits (J.n * PermutationTapeMachine.width J.h))
  let next (g : Bool) := OwfCommit.SimulatorTapeRealization.conditional R J.graph g ∘
    SimulatorTapeRealization.decodeTape J.h J.n
  have inner (g : Bool) : (mix μ (next g)).rank b = 2^(J.n * PermutationTapeMachine.width J.h) * (extra J.n+1) := by
    have rankT (t : Bits (J.n * PermutationTapeMachine.width J.h)) : (next g t).rank b = extra J.n+1 :=
      conditional_rank ..
    rw [rank_mix_of_const μ (next g) b _ rankT]
    simp
  change (mix (PMF.uniformOfFintype Bool) (fun g => mix μ (next g))).rank b = _
  rw [rank_mix_of_const _ _ _ _ inner, Fintype.card_bool]

theorem tape_workspace (extra : ℕ → ℕ) (J : Round) :
    InstrumentDilation.workspace (tapeInstrument (A := native extra) (P := protocol) () J) =
      1 + 4 * (2^(J.n * PermutationTapeMachine.width J.h) * (extra J.n+1)) := by
  simp [InstrumentDilation.workspace, InstrumentDilation.Record, Fintype.card_sigma, tape_rank]
  omega

attribute [local irreducible] tapeInstrument RoundGenerator.Compiler.result

def probe (n : ℕ) : Round := ⟨n,0,fun _ => false,1,⟨0,by simp [logSquaredRounds]⟩⟩

/-- Extra Kraus entries can make the required number of qubits exceed
every polynomial, even with one-dimensional private memory. -/
def inflated (n : ℕ) : ℕ := 2^((n+1)^(n+1))

def workspaceBits (extra : ℕ → ℕ) (J : Round) : ℕ :=
  Nat.clog 2 (InstrumentDilation.workspace (tapeInstrument (A := native extra) (P := protocol) () J))

theorem inflated_width_at (J : Round) : (J.n+1)^(J.n+1) ≤ workspaceBits inflated J := by
  let w := InstrumentDilation.workspace (tapeInstrument (A := native inflated) (P := protocol) () J)
  have lower : 2^((J.n+1)^(J.n+1)) ≤ w := by
    dsimp only [w]
    rw [tape_workspace, inflated]
    let t := 2^(J.n * PermutationTapeMachine.width J.h)
    let N := 2^((J.n+1)^(J.n+1))
    have h : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
    have inc := Nat.mul_le_mul_right (N+1) h
    change N ≤ 1 + 4 * (t * (N+1))
    omega
  have top := Nat.le_pow_clog Nat.one_lt_two w
  change (J.n+1)^(J.n+1) ≤ Nat.clog 2 w
  by_contra h
  exact ((Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_of_not_ge h)).not_ge (lower.trans top))

theorem inflated_width (n : ℕ) : (n+1)^(n+1) ≤ workspaceBits inflated (probe n) := inflated_width_at (probe n)

private theorem nonpolynomial (v : ℕ → ℕ) (large : ∀ n, (n+1)^(n+1) ≤ v n) :
    ¬ ∃ c k : ℕ, ∀ n, v n ≤ c*(n+1)^k := by
  rintro ⟨c,k,bound⟩
  let n := c+k
  have step : c*(n+1)^k < (n+1)^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [n]; omega) (Nat.pow_pos (by omega))
  have high : (n+1)^(k+1) ≤ (n+1)^(n+1) := Nat.pow_le_pow_right (by omega) (by dsimp [n]; omega)
  exact (step.trans_le (high.trans (large n))).not_ge (bound n)

theorem inflated_nonpolynomial : ¬ ∃ c k : ℕ, ∀ n, workspaceBits inflated (probe n) ≤ c*(n+1)^k :=
  nonpolynomial _ inflated_width

/-- The pre-existing canonical backend cannot certify this raw verifier.
The chosen protocol and probe graph keep the round schedule linear in `n`. -/
theorem no_canonical (G : GateSet) :
    IsEmpty (SZKForwardBackend.Canonical (native inflated) G protocol) := by
  constructor
  intro S
  apply inflated_nonpolynomial
  let V : (native inflated).Verifier := ()
  obtain ⟨c,k,alloc⟩ := S.allocation_bound V
  refine ⟨1+6*c,k+1,fun n => ?_⟩
  let J := probe n
  have size : J.size = n+1 := by simp [J,probe,Round.size,SimulatorCost.size]
  have count : (forward protocol J.n J.h).length = 6+n := by
    simp [J,probe,forward_length,edgeOrder]
  have charge : (((forward protocol J.n J.h).map (S.allocation V J)).sum) ≤
      (forward protocol J.n J.h).length * (c * (n+1)^k) := by
    let stages := forward protocol J.n J.h
    have per (op : ForwardOp protocol J.n J.h) : S.allocation V J op ≤ c * (n+1)^k := by
      rw [← size]
      exact alloc J op
    change (stages.map (S.allocation V J)).sum ≤ stages.length * (c * (n+1)^k)
    induction stages with
    | nil => simp
    | cons op rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (per op) ih).trans_eq (Nat.add_comm _ _)
  have width := S.workspace_bound V J
  change workspaceBits inflated J ≤ resourceSize protocol J (S.allocation V J) at width
  unfold resourceSize at width
  rw [count] at charge
  rw [size] at width
  have grow : n+1 ≤ (n+1)^(k+1) := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ n+1 by omega) (show 1 ≤ k+1 by omega)
  calc
    workspaceBits inflated (probe n) ≤ n+1 + (6+n) * (c*(n+1)^k) := by
      exact width.trans (Nat.add_le_add_left charge _)
    _ ≤ (n+1)^(k+1) + 6*(n+1) * (c*(n+1)^k) :=
      Nat.add_le_add grow (Nat.mul_le_mul_right _ (by omega))
    _ = (1+6*c)*(n+1)^(k+1) := by rw [pow_succ]; ring

theorem required_format_width (extra : ℕ → ℕ) (J : Round) :
    Nat.clog 2 J.d + SZKPhaseLayout.width (tapeInstrument (A := native extra) (P := protocol) () J) + 2 =
      Nat.clog 2 J.d + workspaceBits extra J + 3 := by
  rfl

/-- The literal width required by the canonical phase format cannot be
emitted by any of the fixed polynomial-clock transducers. -/
theorem no_format_compiler (S : RoundGenerator.Compiler) :
    ¬ ∀ n, (S.result (probe n)).block.qubits = workspaceBits inflated (probe n) + 3 := by
  intro widths
  apply inflated_nonpolynomial
  obtain ⟨c,k,bound⟩ := S.polynomial
  refine ⟨c,k,fun n => ?_⟩
  have charge := bound (probe n)
  have size : (probe n).size = n+1 := by simp [probe,Round.size,SimulatorCost.size]
  rw [size] at charge
  have charged (J : Round) (o : RoundGenerator.Output) : o.block.qubits ≤ RoundGenerator.charge J o := by
    unfold RoundGenerator.charge
    omega
  have each := charged (probe n) (S.result (probe n))
  have h := each.trans charge
  rw [widths n] at h
  omega

end
end OwfCommit.VerifierScope
