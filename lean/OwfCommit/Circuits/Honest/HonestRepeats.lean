import OwfCommit.Circuits.Honest.HonestRequests
import OwfCommit.Simulation.Randomness.Compute

/-!
# Honest graph executions from the finite rank tape

We use the actual bounded permutation sampler, including its fallback.
Each repetition has a separate rank tape, sender tapes, receiver tapes
and a challenge bit. The output is the ordered list of wire records
followed by the acceptance bit of the repeated argument.
-/

namespace OwfCommit.CircuitHonest

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pack pair)
open WordAlgorithmFields (fields)
open WordAlgorithmScan (project wrap)
open WordAlgorithmLoop (Range)
open GateArithmeticTable (room lift)
open GateArithmeticPacket (cat)
open GraphAccessCycle (liftWord)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open SimulatorCoinsBits (ranks decode)
open ArgumentReduction
open HamiltonianProtocol
open GraphWire (frame)
open MatrixGuess (entries)
open SequentialSoundness (logSquaredRounds)

set_option maxHeartbeats 180000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

variable {R : Relation} {P : BitProtocol} {D : Compiler R} {n h : ℕ}
    {d : ℕ → ℕ} {f : FunctionFamily d}

/-- All the random bits for one honest round, prior to the permutation scan. -/
structure Coins (P : BitProtocol) (n h : ℕ) where
  rank : Bits (ranks n h)
  sender : Edge h → Bits (P.senderCoins n)
  receiver : Edge h → Bits (P.receiverCoins n)
  challenge : Bool

namespace Coins

def input (c : Coins P n h) : Message :=
  frame (List.ofFn c.rank) ++ (frame (Edges.tapes c.sender) ++
    (frame (Edges.tapes c.receiver) ++ [c.challenge]))

def tapes (c : Coins P n h) : RoundTapes P n h :=
  ⟨decode n h c.rank,c.sender,c.receiver⟩

end Coins

def wire {h : ℕ} (a : RoundRecord h) : Message :=
  frame (Edges.logs a.commitments) ++ a.challenge :: WireSoundness.encodeAnswer a.response

def play (z : Translation D) (c : Coins P z.n (D.toBinary.toReduction.target z.n z.x).vertices) :=
  honestRound P z.n (D.toBinary.toReduction.target z.n z.x).graph (orderedCycle z.order) c.tapes c.challenge

theorem play_answer (z : Translation D) (c : Coins P z.n (D.toBinary.toReduction.target z.n z.x).vertices) :
    Edges.response P z.n (D.toBinary.toReduction.target z.n z.x).graph z.order c.tapes.permutation
      c.sender (play z c).commitments c.challenge =
    WireSoundness.encodeAnswer (play z c).response := by
  unfold play honestRound
  cases b : c.challenge <;> rfl

theorem round (hf : Secure f) {X : Type} {r : X → ℕ} {u : X → Message}
    (z : X → Translation D)
    (c : ∀ x, Coins (protocol hf) (z x).n (D.toBinary.toReduction.target (z x).n (z x).x).vertices)
    (input : Fits r u) (N : Computes r u (digits fun x => (z x).n))
    (U : Computes r u (fun x => (z x).x)) (W : Computes r u (fun x => (z x).w))
    (Z : Computes r u (fun x => (c x).input)) :
    Computes r u (fun x => wire (play (z x) (c x))) ∧
    Computes r u (fun x => [(play (z x) (c x)).accepts (protocol hf) (z x).n
      (D.toBinary.toReduction.target (z x).n (z x).x).graph]) := by
  obtain ⟨E⟩ := (ProtocolConstructionEndpoint.honest_efficiency_correctness_hiding hf).1
  let G := fun x => D.toBinary.toReduction.target (z x).n (z x).x
  let π := fun x => (c x).tapes.permutation
  let t := fun x => (play (z x) (c x)).commitments
  obtain ⟨H,V⟩ := ArgumentImplementationDirected.target D input N U
  obtain ⟨A,F⟩ := project input Z
  obtain ⟨S,L⟩ := project input F
  obtain ⟨Y,B⟩ := project input L
  have J := SimulatorCoinsSelect.table (v := fun x => (c x).rank) input N H A
  have O := Order.translated D input N U W (fun x => (z x).ok)
  have sk := Edges.readTapes (v := fun x => (c x).sender) input H S
  have rk := Edges.readTapes (v := fun x => (c x).receiver) input H Y
  have T := Edges.commitments (g := fun x => (G x).graph) (π := π)
    (s := fun x => (c x).sender) (a := fun x => (c x).receiver)
    E (schedule hf).rounds input N H V J sk rk
  have M := Edges.compute (g := fun x => (G x).graph) (π := π)
    (s := fun x => (c x).sender) (t := t) (b := fun x => (c x).challenge)
    E input N H V J O sk T B
  have A' := M.output (w := fun x => WireSoundness.encodeAnswer (play (z x) (c x)).response)
    (fun x => play_answer (z x) (c x))
  have check := GraphAccessWire.verifier (G := G) (t := t) (b := fun x => (c x).challenge)
    (normalized hf).secure (TargetReductionEndpoint.code hf) (normalized hf).code
    input N H V T B A'
  exact ⟨cat input (wrap input T) (cat input B A'),check.output fun x =>
    congrArg (fun b => [b]) (WireSoundness.check_encodeAnswer ..)⟩

structure Repetitions (P : BitProtocol) (D : Compiler R) where
  sample : Translation D
  coins : Fin (logSquaredRounds sample.n) → Coins P sample.n (D.toBinary.toReduction.target sample.n sample.x).vertices

namespace Repetitions

variable (q : Repetitions P D)

def input : Message :=
  pack q.sample.n (frame q.sample.x ++ (frame q.sample.w ++ fields fun i => (q.coins i).input))

def log := D.toBinary.toReduction.repeatedRun P q.sample.n q.sample.x q.sample.w
  (fun i => (q.coins i).tapes) (fun i => (q.coins i).challenge)

theorem log_eq : q.log = some (fun i => play q.sample (q.coins i)) := by
  rw [log,WitnessPreservingReduction.repeatedRun,q.sample.ok]
  rfl

def output : Message :=
  let records := q.log.elim [] fun t => fields fun i => wire (t i)
  records ++ [repeatedCheck P q.sample.n (D.toBinary.toReduction.target q.sample.n q.sample.x).graph q.log]

def flag (i : Fin (logSquaredRounds q.sample.n)) :=
  (play q.sample (q.coins i)).accepts P q.sample.n (D.toBinary.toReduction.target q.sample.n q.sample.x).graph

theorem output_eq :
    fields (fun i => wire (play q.sample (q.coins i))) ++ [(List.ofFn q.flag).all id] = q.output := by
  rw [output,log_eq]
  dsimp only [Option.elim_some,repeatedCheck]
  apply congrArg (_ ++ ·)
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_ofFn,forall_exists_index,id_eq,decide_eq_true_eq]
  constructor
  · intro h i
    exact h _ i rfl
  · rintro h _ i rfl
    exact h i

theorem circuit (hf : Secure f) (C : Compiler R) :
    Realizes (input (P := protocol hf) (D := C)) output := by
  let r := fun q : Repetitions (protocol hf) C => q.input.length
  let n := fun q : Repetitions (protocol hf) C => q.sample.n
  let rounds := fun q => logSquaredRounds (n q)
  let rest := fun q : Repetitions (protocol hf) C => frame q.sample.x ++
    (frame q.sample.w ++ fields fun i => (q.coins i).input)
  have h : Fits r (pair n rest) := self _
  have N := WordAlgorithmPair.head h
  obtain ⟨X,U⟩ := project h (WordAlgorithmPair.tail h)
  obtain ⟨W,Y⟩ := project h U
  have K := ArgumentImplementationCount.rounds h N
  have F := room h K
  have J := GateArithmeticTable.index h K
  have I := WordAlgorithmRecords.get (n := fun i : Range rounds => rounds i.1)
    (v := fun i j => (i.1.coins j).input) (i := fun i => i.2) F (liftWord h K Y) J
  obtain ⟨O,B⟩ := round hf (D := C) (fun i : Range rounds => i.1.sample) (fun i => i.1.coins i.2)
    F (lift h K N) (liftWord h K X) (liftWord h K W) I
  have A := WordAlgorithmRecords.build (n := rounds)
    (v := fun q i => wire (play q.sample (q.coins i))) h K O
  have V := WordAlgorithmGather.every (n := rounds) (b := flag) h K B
  exact realizes_iff.mpr ((cat h A V).output fun q => q.output_eq)

end Repetitions

end OwfCommit.CircuitHonest
