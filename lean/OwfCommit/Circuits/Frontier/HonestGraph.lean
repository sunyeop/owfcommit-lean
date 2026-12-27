import OwfCommit.Circuits.Frontier.HonestReduction
import OwfCommit.Trees.NativeHonestTree

/-!
# Online execution of the graph argument using measured Cslib circuits

For each edge, feed the measured prover message to the receiver and
append the actual measured reply. The challenge is used only after
collecting the commitments. Both challenge responses are verified on
their measured raw bytes. The same rank tape drives all edges in a round.
-/

namespace OwfCommit.FrontierCircuit.Honest.ArgumentCode

open ArgumentReduction (Relation RoundRecord)
open UniformDirectedCompiler (Compiler)
open CircuitHonest (Trial Translation Repetitions Coins Send Respond Check
  wire play play_answer)
open CircuitHonest.Edges (edge logs)
open HamiltonianProtocol
open NativeHonestTree (sampleTuple)
open GraphAccessBasic (pos edge_pos)
open WordAlgorithmFields (fields)
open MatrixGuess (entries)
open SequentialSoundness (logSquaredRounds)
open GraphWire (frame)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000
set_option maxRecDepth 2400

private theorem sample_eq {X : Type} {k : ℕ} (f : Fin k → PMF X) (x : Fin k → X)
    (h : ∀ i, f i = PMF.pure (x i)) : sampleTuple k f = PMF.pure x := by
  induction k with
  | zero => rw [sampleTuple,show (Fin.elim0 : Fin 0 → X) = x from Subsingleton.elim _ _]
  | succ k ih =>
    rw [sampleTuple,h 0,PMF.pure_bind,ih _ (Fin.tail x) (fun i => h i.succ),
      PMF.pure_map,Fin.cons_self_tail]

variable {R : Relation} {P : BitProtocol} {D : Compiler R} (U : ArgumentCode P D)
    (z : Translation D)
    (a : Coins P z.n (D.toBinary.toReduction.target z.n z.x).vertices)

section Edge
variable (i : Fin (entries (D.toBinary.toReduction.target z.n z.x).vertices))

def one : Trial P :=
  ⟨z.n,relabelGraph a.tapes.permutation (D.toBinary.toReduction.target z.n z.x).graph (edge i),
    a.sender (edge i),a.receiver (edge i)⟩

def pulse (t : Transcript) : PMF Transcript :=
  (U.send.measure ⟨z.n,z.x,a.rank,i,a.sender (edge i),t⟩).bind fun w =>
    (U.commitment.calls.measure (.reply z.n (a.receiver (edge i)) t w)).map fun b =>
      t ++ [(w,b)]

theorem pulse_eq (t : Transcript) : U.pulse z a i t = PMF.pure ((one z a i).step t) := by
  rw [pulse,Program.correct_law,PMF.pure_bind,Hardware.correct_law,PMF.pure_map]
  rfl

def exchanges : ℕ → PMF Transcript
  | 0 => PMF.pure []
  | k+1 => (exchanges k).bind (U.pulse z a i)

theorem exchanges_eq (k : ℕ) : U.exchanges z a i k = PMF.pure ((one z a i).trace k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [exchanges,ih,PMF.pure_bind,pulse_eq,Trial.trace_next]

theorem edge_eq : U.exchanges z a i (P.rounds z.n) =
    PMF.pure ((play z a).commitments (edge i)) :=
  U.exchanges_eq z a i _

end Edge

def commit : PMF (Commitments (D.toBinary.toReduction.target z.n z.x).vertices) :=
  (sampleTuple _ (fun i => U.exchanges z a i (P.rounds z.n))).map fun t e => t (pos e)

theorem commit_eq : U.commit z a = PMF.pure (play z a).commitments := by
  rw [commit,sample_eq _ (fun i => (play z a).commitments (edge i)) (U.edge_eq z a),
    PMF.pure_map]
  congr 1
  funext e
  exact congrArg (play z a).commitments (edge_pos e)

def round : PMF (Message × Bool) :=
  (U.commit z a).bind fun t =>
    (U.response.measure ⟨z,a.rank,a.sender,t,a.challenge⟩).bind fun w =>
      (U.verifier.measure ⟨z.n,z.x,t,a.challenge,w⟩).map fun b =>
        (frame (logs t) ++ a.challenge :: w,b.headD false)

theorem round_eq : U.round z a = PMF.pure (wire (play z a),
    (play z a).accepts P z.n (D.toBinary.toReduction.target z.n z.x).graph) := by
  have answer : Respond.output (⟨z,a.rank,a.sender,(play z a).commitments,a.challenge⟩ :
      Respond P D) = WireSoundness.encodeAnswer (play z a).response := play_answer z a
  rw [round,commit_eq,PMF.pure_bind,Program.correct_law,PMF.pure_bind,
    answer,Program.correct_law,PMF.pure_map]
  have checked := WireSoundness.check_encodeAnswer P z.n
    (D.toBinary.toReduction.target z.n z.x).graph (play z a).commitments a.challenge
    (play z a).response
  exact congrArg (fun b => PMF.pure (wire (play z a),b)) checked

variable (q : Repetitions P D)

def repeated : PMF Message :=
  (sampleTuple (logSquaredRounds q.sample.n)
    (fun i => U.round q.sample (q.coins i))).map fun t =>
      fields (fun i => (t i).1) ++ [(List.ofFn (fun i => (t i).2)).all id]

theorem repeated_eq : U.repeated q = PMF.pure q.output := by
  let out := fun i => (wire (play q.sample (q.coins i)),q.flag i)
  rw [repeated,sample_eq _ out (fun i => U.round_eq q.sample (q.coins i)),PMF.pure_map]
  exact congrArg PMF.pure q.output_eq

theorem online_eq_static : U.repeated q = U.replay.measure q := by
  rw [U.repeated_eq,Program.correct_law]

theorem complete (ok : PerfectlyCorrect P) (h : R q.sample.x q.sample.w) :
    U.repeated q =
      PMF.pure (fields (fun i => wire (play q.sample (q.coins i))) ++ [true]) := by
  rw [U.repeated_eq,q.accepts ok h]

theorem retained {Y : Type} (p : PMF (Repetitions P D)) (keep : Repetitions P D → Y) :
    (p.bind fun z => (U.repeated z).map fun w => (keep z,w)) =
      p.map fun z => (keep z,z.output) := by
  simp only [U.online_eq_static]
  exact U.replay.retained p keep

end
end OwfCommit.FrontierCircuit.Honest.ArgumentCode
