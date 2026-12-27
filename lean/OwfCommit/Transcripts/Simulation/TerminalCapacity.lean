import OwfCommit.Transcripts.Simulation.TerminalReach
import OwfCommit.Transcripts.Simulation.TerminalGenerator
import OwfCommit.Transcripts.Encoding.Schedule

/-!
# A single public polynomial for packet and buffer capacity

The sender guard, honest opening program, verifier reply bound, source
reduction and the actual sampled repetition count determine the common
width. The width is independent of witness, coins and reference system.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open ClassicalInteraction GuessCircuitCost MatrixGuess VerifiedSimulation
open HamiltonianProtocol SequentialSoundness RelationExecution ArgumentReduction
open TranscriptBuffer (Presentation Processor Register Bounded Execution publicSize roundCost)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open WordAlgorithmGrowth
open UniformWordMachine (Machine)
open private OwfCommit.TranscriptBuffer.total_poly from OwfCommit.Transcripts.Encoding.Capacity
noncomputable section
set_option maxHeartbeats 770000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false

variable {A : NativePrograms} {V : A.Verifier} (S : Presentation A V)
  {P : BitProtocol} (E : Protocol P) {U : ℕ → ℕ}

def packetLimit (U : ℕ → ℕ) (J : Round) :=
  Reach.budget (S.atRound J) J E (U J.n)

theorem packet_poly (p : Poly id U) : Poly Round.size (packetLimit S E U) := by
  have F := RoundInputCodeInput.roomFor
  have n := WordAlgorithmJoin.size F RoundInputCodeInput.parameter
  have v := WordAlgorithmJoin.size F RoundInputCodeInput.vertices
  have e := WordAlgorithmJoin.size F (VerifierQueryBinary.count F RoundInputCodeInput.vertices)
  have sender := (E.scale.sender.restrict Round.n).raise n
  have rounds := (E.scale.rounds.restrict Round.n).raise n
  have u := (p.restrict Round.n).raise n
  have t := VerifierQuerySize.tracePoly u S.polynomial rounds
  have one := const Round.size 1
  have two := const Round.size 2
  have three := const Round.size 3
  have op := (((n.add (two.mul t)).add (two.mul sender)).add (const _ 4)).fuel E.code.opening
  have ans := (one.add (v.pow 2)).add (e.mul ((two.mul op).add two))
  have reply := (((two.mul e).add three).add ((two.mul t).add one)).add ((two.mul u).add one)
  have ph := (two.add reply).add ((two.mul ans).add one)
  have stopped := ((two.mul e).add (two.mul u)).add three
  have hist := (e.mul ((two.mul t).add one)).add stopped
  exact ph.add (((two.mul F).add one).add hist)

variable {K R} (D : WitnessPreservingReduction K R)
  (W : Writer) (H : Processor) (n : ℕ) (X : TrueSample R) (B : ℕ)

def Packets (U : ℕ → ℕ) : Prop :=
  let Y := lifted D A V n X
  ∀ i, packetLimit S E U ⟨n,Y.vertices,Y.graph,Y.privateDim,i⟩ ≤ B

/-- No oversized-input fallback is used by the instrument on the right.
Its write rule is one and the same fixed-width NAND circuit in all rounds. -/
theorem fixed (guard : ∀ n, Guard P n (U n)) (fit : Packets S E D n X B U)
    (a : Register B) :
    sourceReal D A V P n X (TranscriptBuffer.update B) a =
      state S P (W.step B B) n D X a := by
  let Y := lifted D A V n X
  let u := writeBlock W.transform B
  have ok : ∀ z : Message, z.length ≤ B → u z = W.step B B z := by
    intro z bound
    exact funext fun b => (W.step_eq bound B b).symm
  have each (i : Fin (logSquaredRounds n)) :
      play S P u n Y.vertices Y.graph Y.witness Y.privateDim Y.validCycle Y.containsCycle i =
      play S P (W.step B B) n Y.vertices Y.graph Y.witness Y.privateDim
        Y.validCycle Y.containsCycle i := by
    let J : Round := ⟨n,Y.vertices,Y.graph,Y.privateDim,i⟩
    exact Reach.sampled_eq (S.atRound J) J E B (U n) (fit i) ok (guard n)
      Y.witness Y.validCycle Y.containsCycle
  have eq :
      run S P u n Y.vertices Y.graph Y.witness Y.privateDim Y.validCycle Y.containsCycle =
      run S P (W.step B B) n Y.vertices Y.graph Y.witness Y.privateDim
        Y.validCycle Y.containsCycle := by
    unfold run
    rw [funext each]
  refine (source _ S P u n D X a (handles_write W.accurate B)).trans ?_
  unfold state
  dsimp only
  rw [eq]

/-- The same monomial bounds both the complete stored result and each
terminal packet, even though a packet contains additional input fields. -/
theorem capacity (p : Poly id U) (guard : ∀ n, Guard P n (U n)) :
    ∃ c k, ∀ n (X : TrueSample R),
      let L := TranscriptBuffer.width c k (publicSize n X)
      Bounded D A V P n X L ∧ Packets S E D n X L U := by
  obtain ⟨c,k,each⟩ := (TranscriptBuffer.round_poly E S p).add (packet_poly S E p)
  obtain ⟨a,l,fit⟩ := OwfCommit.TranscriptBuffer.total_poly D c k
  have logFit (J : Round) : roundCost E S U J ≤ c*(J.size+1)^k :=
    (Nat.le_add_right ..).trans (each J)
  have packetFit (J : Round) : packetLimit S E U J ≤ c*(J.size+1)^k :=
    (Nat.le_add_left ..).trans (each J)
  refine ⟨a,l,?_⟩
  intro n X
  let Y := lifted D A V n X
  have bound := fit (n,X.statement,X.privateDim)
  refine ⟨(TranscriptBuffer.repeated E S guard logFit n Y.vertices Y.privateDim
    Y.graph Y.witness Y.validCycle Y.containsCycle).mono bound,?_⟩
  intro i
  let J : Round := ⟨n,Y.vertices,Y.graph,Y.privateDim,i⟩
  have pos : 0 < logSquaredRounds n := Nat.zero_lt_of_lt i.isLt
  exact (packetFit J).trans ((Nat.le_mul_of_pos_left _ pos).trans bound)

/-- Every terminal packet fits, the fixed-width writer realizes the
observed joint state for any starting register, and the scheduled reader
recovers the transcript from the initialized buffer. -/
structure Complete (U : ℕ → ℕ) : Prop where
  packets : Packets S E D n X B U
  result : ∀ a : Register B,
    sourceReal D A V P n X (TranscriptBuffer.update B) a = state S P (W.step B B) n D X a
  readout : Execution D A V P H n X B

/-- One pair of machines generates the writer and reader from the public
input size. Their clocks and the aggregate recording and readout costs
have a common polynomial bound. -/
def Scheduled (U : ℕ → ℕ) : Prop :=
  ∃ (c k : ℕ) (M N : Machine),
    W.Generates c k M ∧ H.Generates c k N ∧
    Poly id (fun s => M.fuel s + N.fuel s + W.budget H (TranscriptBuffer.width c k s)) ∧
    ∀ n (X : TrueSample R),
      Complete S E D W H n X (TranscriptBuffer.width c k (publicSize n X)) U

theorem schedule (p : Poly id U) (guard : ∀ n, Guard P n (U n)) :
    Scheduled S E D W H U := by
  obtain ⟨c,k,ok⟩ := capacity S E D p guard
  obtain ⟨M,m⟩ := W.generate c k
  obtain ⟨N,g⟩ := H.generate c k
  refine ⟨c,k,M,N,m,g,W.cost H c k M N,?_⟩
  intro n X
  obtain ⟨fit,pkts⟩ := ok n X
  exact ⟨pkts,fixed S E D W n X _ guard pkts,TranscriptBuffer.execution D A V P H fit⟩

end
end OwfCommit.TranscriptBridge.Terminal
