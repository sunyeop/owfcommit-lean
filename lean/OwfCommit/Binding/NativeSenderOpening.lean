import OwfCommit.Arguments.Graph.ProverResponseLaw
import OwfCommit.Quantum.OutputChannel
import OwfCommit.Commitment.PublicStop

/-!
# The opening experiment for an adaptive quantum sender

The honest receiver draws one tape for the entire commit phase. At each round a sender
instrument can depend on the public transcript and private classical control. Its
outcome determines both the next report and the posterior state. Aborted trajectories
contribute zero to the opening test.
-/
namespace OwfCommit.NativeSenderOpening

open ClassicalInteraction PrefixExecution ProverInstruments Matrix
open scoped Classical ComplexOrder ENNReal
noncomputable section

/-- At a fixed length, a sender specifies its memory, adaptive instruments, opening channel,
basis labels for the bit and witness, and the final binary test. -/
structure Circuit where
  memory : ℕ
  output : ℕ
  Control : Type
  control : Control
  initial : State memory
  send : ℕ → Transcript → Control → Action Control memory
  prepare : Transcript → Control → OutputChannel.Channel memory output
  bit : Transcript → Control → Fin output → Bool
  witness : Transcript → Control → Fin output → Message
  distinguish : Transcript → Control → Instrument Bool output

/-- A live history with the receiver's tape, public exchanges and the sender's classical
control and conditional quantum state. -/
structure Position (A : Circuit) (P : BitProtocol) (n : ℕ) where
  tape : Bits (P.receiverCoins n)
  transcript : Transcript
  control : A.Control
  state : State A.memory

variable (A : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

def start (r : Bits (P.receiverCoins n)) : Position A P n := ⟨r,[],A.control,A.initial⟩

def exchange (p : Position A P n) (m : Message) : Transcript :=
  p.transcript ++ [(m, P.reply n p.tape p.transcript m)]

/-- Extend the history with the honest reply, using the same receiver tape. Abort on a
missing sender report or a failed public check. -/
def reply (p : Position A P n) : Option (Message × (A.Control × State A.memory)) →
    Option (Position A P n)
  | none => none
  | some (m,c,ρ) =>
    let t := exchange A P n p m
    if live t then some ⟨p.tape,t,c,ρ⟩ else none

/-- Use the actual sender instrument and the protocol's receiver reply.
The first failed public check ends the opening experiment. -/
def process : Process (Position A P n) where
  initial := (PMF.uniformOfFintype (Bits (P.receiverCoins n))).map (start A P n)
  step j p := ((A.send j p.transcript p.control).run p.state).map (reply A P n live p)

abbrev run := (process A P n live).run (P.rounds n)

/-- Attach the posterior for this instrument outcome to the reported message and next
control. -/
def report (p : Position A P n) (j : ℕ) (i : Fin (A.send j p.transcript p.control).outcomes) :
    Option (Message × (A.Control × State A.memory)) :=
  let I := A.send j p.transcript p.control
  (I.report i).map fun (m,c) => (m,c,I.posterior p.state i)

theorem step_outcomes (j : ℕ) (p : Position A P n) :
    (process A P n live).step j p = ((A.send j p.transcript p.control).outcomeLaw p.state).map
      (fun i => reply A P n live p (report A P n p j i)) := by
  unfold process Action.run
  simp only [PMF.map_comp, Function.comp_def]
  rfl

/-- A path uses an instrument outcome of positive Born weight at each call
and holds fixed the same receiver coins from start to finish. -/
inductive Reached : ℕ → Position A P n → Prop where
  | start (r : Bits (P.receiverCoins n)) : Reached 0 (start A P n r)
  | next {j : ℕ} {p q : Position A P n} (prior : Reached j p)
      (i : Fin (A.send j p.transcript p.control).outcomes)
      (weight : i ∈ ((A.send j p.transcript p.control).outcomeLaw p.state).support)
      (report : reply A P n live p (report A P n p j i) = some q) : Reached (j+1) q

/-- A live position is reachable in `j` steps precisely when it occurs in the support of the
measured process after `j` steps. -/
theorem reached_iff_support (j : ℕ) (p : Position A P n) :
    Reached A P n live j p ↔ some p ∈ ((process A P n live).run j).support := by
  induction j generalizing p with
  | zero =>
    change Reached A P n live 0 p ↔ some p ∈
      (((PMF.uniformOfFintype (Bits (P.receiverCoins n))).map (start A P n)).map some).support
    rw [PMF.map_comp, PMF.mem_support_map_iff]
    constructor
    · intro reached
      cases reached with | start r => exact ⟨r,by simp,rfl⟩
    · rintro ⟨r,_,eq⟩
      obtain rfl := Option.some.inj eq.symm
      exact .start r
  | succ j ih =>
    rw [Process.run, PMF.mem_support_bind_iff]
    constructor
    · intro reached
      cases reached with
      | next prior i weight row =>
        refine ⟨some _,(ih _).mp prior,?_⟩
        rw [Process.advance, step_outcomes, PMF.mem_support_map_iff]
        exact ⟨i,weight,row⟩
    · rintro ⟨prior,positive,step⟩
      rcases prior with _ | prior
      · simp [Process.advance] at step
      · rw [Process.advance, step_outcomes, PMF.mem_support_map_iff] at step
        obtain ⟨i,weight,row⟩ := step
        exact .next ((ih _).mpr positive) i weight row

theorem Reached.length {j : ℕ} {p : Position A P n} (h : Reached A P n live j p) :
    p.transcript.length = j := by
  induction h with
  | start => rfl
  | @next j p q _ i _ row ih =>
    generalize report A P n p j i = result at row
    rcases result with _ | ⟨m,c,ρ⟩
    · cases row
    · by_cases accepted : live (exchange A P n p m) = true
      · have eq : (⟨p.tape,exchange A P n p m,c,ρ⟩ : Position A P n) = q :=
          Option.some.inj (by simpa only [reply,accepted,ite_true] using row)
        subst q
        simp [exchange, ih]
      · simp [reply,accepted] at row

theorem Reached.valid {j : ℕ} {p : Position A P n} (h : Reached A P n live j p)
    (initial : live [] = true) : live p.transcript = true := by
  induction h with
  | start => exact initial
  | @next j p q _ i _ row _ =>
    generalize report A P n p j i = result at row
    rcases result with _ | ⟨m,c,ρ⟩
    · cases row
    · by_cases accepted : live (exchange A P n p m) = true
      · have eq : (⟨p.tape,exchange A P n p m,c,ρ⟩ : Position A P n) = q :=
          Option.some.inj (by simpa only [reply,accepted,ite_true] using row)
        subst q
        exact accepted
      · simp [reply,accepted] at row

private theorem map_finite {X Y : Type} (p : PMF X) (f : X → Y) (h : p.support.Finite) :
    (p.map f).support.Finite := by rw [PMF.support_map]; exact h.image f

private theorem run_finite (j : ℕ) : ((process A P n live).run j).support.Finite := by
  induction j with
  | zero => exact map_finite _ _ (map_finite _ _ (Set.toFinite _))
  | succ j ih =>
    rw [Process.run, PMF.support_bind]
    apply ih.biUnion
    intro p _
    rcases p with _ | p
    · rw [Process.advance, PMF.support_pure]
      exact Set.finite_singleton _
    · rw [Process.advance, step_outcomes]
      exact map_finite _ _ (Set.toFinite _)

def readEffect {d : ℕ} (I : Instrument Bool d) (b : Bool) : Operator d :=
  ∑ j, (I.kraus b j)ᴴ * I.kraus b j

theorem readEffect_pos {d : ℕ} (I : Instrument Bool d) (b : Bool) : (readEffect I b).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _

theorem readEffect_le_one {d : ℕ} (I : Instrument Bool d) : (1-readEffect I true).PosSemidef := by
  have total := I.complete
  change (∑ b, readEffect I b) = 1 at total
  rw [Fintype.sum_bool] at total
  rw [← total, add_sub_cancel_left]
  exact readEffect_pos I false

/-- Trace pairing with the effect is the original Born mass of the
distinguisher's measured output, for any subnormalized challenge state. -/
theorem readEffect_trace {d : ℕ} (I : Instrument Bool d) (b : Bool) (ρ : Operator d) :
    ((readEffect I b) * ρ).trace = ∑ j, (I.kraus b j * ρ * (I.kraus b j)ᴴ).trace := by
  rw [readEffect, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun j _ => (Matrix.trace_mul_cycle _ _ _).symm

/-- Prepare the opening on the retained sender state and use the distinguishing instrument
for the final acceptance effect. -/
def localTest (p : Position A P n) : OpeningTest where
  dim := A.output
  transcript _ := p.transcript
  bit := A.bit p.transcript p.control
  witness := A.witness p.transcript p.control
  state := (A.prepare p.transcript p.control).apply p.state.density
  effect := readEffect (A.distinguish p.transcript p.control) true
  state_pos := (A.prepare p.transcript p.control).apply_pos p.state.positive
  trace_le_one := by rw [OutputChannel.Channel.trace_apply,p.state.normalized]; simp
  effect_pos := readEffect_pos _ true
  effect_le_one := readEffect_le_one _
  classical_state _ _ different := (different rfl).elim
  classical_effect _ _ different := (different rfl).elim

private def abortTest : OpeningTest where
  dim := 1
  transcript _ := []
  bit _ := false
  witness _ := []
  state := 0
  effect := 0
  state_pos := Matrix.PosSemidef.zero
  trace_le_one := by simp
  effect_pos := Matrix.PosSemidef.zero
  effect_le_one := by simpa using (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ))
  classical_state _ _ _ := rfl
  classical_effect _ _ _ := rfl

def endTest : Option (Position A P n) → OpeningTest
  | none => abortTest
  | some p => localTest A P n p

def index : letI := (run_finite A P n live (P.rounds n)).fintype
    Fin (Fintype.card (run A P n live).support) ≃ (run A P n live).support :=
  letI := (run_finite A P n live (P.rounds n)).fintype
  (Fintype.equivFin _).symm

/-- Mix the opening tests of the terminal positions with their original probabilities,
including zero contribution from aborts. -/
def test : OpeningTest :=
  let μ := run A P n live
  let e := index A P n live
  OpeningMixture.mix (fun i => endTest A P n (e i).val) (ProverResponseLaw.prefixWeight μ e)
    (fun _ => ENNReal.toReal_nonneg) (ProverResponseLaw.prefixWeight_sum μ e).le

theorem score_test (challenge : Bool) :
    OpeningMixture.score (test A P n live) P n challenge =
      ∑ i, ProverResponseLaw.prefixWeight (run A P n live) (index A P n live) i *
        OpeningMixture.score (endTest A P n (index A P n live i).val) P n challenge :=
  OpeningMixture.score_mix _ _ (fun _ => ENNReal.toReal_nonneg)
    (ProverResponseLaw.prefixWeight_sum (run A P n live) (index A P n live)).le P n challenge

private theorem endTest_abort_state {o : Option (Position A P n)} (h : o = none)
    (i j : Fin (endTest A P n o).dim) : (endTest A P n o).state i j = 0 := by
  subst o
  rfl

private theorem endTest_live_transcript {o : Option (Position A P n)} {p : Position A P n}
    (h : o = some p) (i : Fin (endTest A P n o).dim) :
    (endTest A P n o).transcript i = p.transcript := by
  subst o
  rfl

/-- Nonzero entries of the submitted opening state have a genuinely
reached, common commit history. The dummy record for abort has zero state. -/
theorem test_state_reachable (a b : Fin (test A P n live).dim)
    (h : (test A P n live).state a b ≠ 0) :
    ∃ p : Position A P n, Reached A P n live (P.rounds n) p ∧
      (test A P n live).transcript a = p.transcript ∧
      (test A P n live).transcript b = p.transcript := by
  let pick := index A P n live
  let T := fun i => endTest A P n (pick i).val
  let e : Fin (test A P n live).dim ≃ (Σ i, Fin (T i).dim) := (Fintype.equivFin _).symm
  change blockDiagonal' (fun i => ((ProverResponseLaw.prefixWeight (run A P n live) pick i : ℝ) : ℂ) •
    (T i).state) (e a) (e b) ≠ 0 at h
  change ∃ p : Position A P n, Reached A P n live (P.rounds n) p ∧
    (T (e a).1).transcript (e a).2 = p.transcript ∧ (T (e b).1).transcript (e b).2 = p.transcript
  generalize e a = left at h ⊢
  generalize e b = right at h ⊢
  obtain ⟨i,u⟩ := left
  obtain ⟨j,v⟩ := right
  by_cases same : i = j
  · subst j
    rw [blockDiagonal'_apply_eq] at h
    cases row : (pick i).val with
    | none =>
      have zero : (T i).state u v = 0 := endTest_abort_state A P n row u v
      simp only [Matrix.smul_apply,zero,smul_zero,ne_eq,not_true_eq_false] at h
    | some p =>
      have supported : some p ∈ (run A P n live).support := row ▸ (pick i).property
      exact ⟨p,(reached_iff_support A P n live _ p).mpr supported,
        endTest_live_transcript A P n row u,endTest_live_transcript A P n row v⟩
  · exact (h (blockDiagonal'_apply_ne _ _ _ same)).elim

/-- For the stopped protocol, the same public rule used by verification
determines whether the actual sender run reaches the opening challenge. -/
def stoppedTest (R : PublicStop.Rule) : OpeningTest :=
  test A (R.protocol P) n (R.valid n)

theorem stopped_reachable (R : PublicStop.Rule) {p : Position A (R.protocol P) n}
    (h : some p ∈ (run A (R.protocol P) n (R.valid n)).support) :
    p.transcript.length = P.rounds n ∧ R.valid n p.transcript = true := by
  have reached := (reached_iff_support A (R.protocol P) n (R.valid n) _ p).mpr h
  exact ⟨reached.length ..,reached.valid A _ _ _ rfl⟩

/-- One program type with an interpretation as a sender and distinguisher for every bit
protocol and security parameter. -/
structure Interpreter where
  Program : Type
  circuit : BitProtocol → Program → ℕ → Circuit

def Interpreter.semantics (I : Interpreter) (efficient : BitProtocol → Prop)
    (live : BitProtocol → ℕ → Transcript → Bool) : SenderSemantics where
  uniformClassicalP := efficient
  Attack := I.Program
  openingTest P p n := test (I.circuit P p n) P n (live P n)

end
end OwfCommit.NativeSenderOpening
