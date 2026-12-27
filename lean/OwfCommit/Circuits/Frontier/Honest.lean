import OwfCommit.Circuits.Frontier.HonestMeter
import OwfCommit.Circuits.Frontier.HonestSlice

/-!
# Honest TM0 and Cslib circuits

Each implementation retains its NAND function and computes the very same
total word function using an external finite TM0 table and a length-only
Cslib circuit generator. The agreement on honest protocol inputs concerns
the actual measured output and the specified encoded protocol record.

The converse results recover the stored NAND witnesses. They make no
claim that quantum polynomial time reduces to classical polynomial time.
-/

namespace OwfCommit.FrontierCircuit.Honest

open CircuitHonest (Trial Batch Repetitions Translation wire play)
open WordAlgorithmFields (fields)
open UniformDirectedCompiler (Compiler)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
open ArgumentReduction (Relation)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 2500

variable {R : Relation} {P : BitProtocol} {D : Compiler R} {m : ℕ → ℕ}
    {d : ℕ → ℕ} {f : FunctionFamily d}

namespace CommitmentCode

variable (C : CommitmentCode P)

theorem trial_retained {Y : Type} (p : PMF (Trial P)) (keep : Trial P → Y) :
    (p.bind fun z => ((C.calls.checked z).map Prod.fst).map fun w => (keep z,w)) =
      p.map fun z => (keep z,z.output) := by
  simp only [C.trial_eq]
  exact C.trial.retained p keep

theorem batch_retained {Y : Type} (p : PMF (Batch P m)) (keep : Batch P m → Y)
    (pub : Public m) :
    (p.bind fun z => (C.calls.batch z).map fun w => (keep z,w)) =
      p.map fun z => (keep z,z.output) := by
  simp only [C.batch_eq pub]
  exact (C.batch m pub).retained p keep

include C in
theorem original : CircuitHonest.Honest P := by
  refine ⟨⟨C.calls.nand,C.calls.valid,C.calls.bound⟩,C.rounds.original.toExecution.realizes,
    C.sender.original.toExecution.realizes,C.receiver.original.toExecution.realizes,
    ⟨C.trial_length.original.toExecution.realizes,C.trial.toExecution.realizes⟩,?_⟩
  intro k h
  have p := (public_iff k).mpr h
  exact ⟨(C.batch_length k p).original.toExecution.realizes,(C.batch k p).toExecution.realizes⟩

end CommitmentCode

theorem Reduction.original (G : Reduction D) : CircuitHonest.Reduction D :=
  ⟨⟨G.statement.nand,fun n x => G.statement.correct (n,x)⟩,
   ⟨G.witness.nand,fun n x w => G.witness.correct (n,x,w)⟩,
   ⟨G.graph.nand,fun n x => G.graph.correct (n,x)⟩,G.translate.toExecution.realizes⟩

theorem ArgumentCode.original (U : ArgumentCode P D) : CircuitHonest.Argument P D :=
  ⟨U.commitment.original,U.reduction.original,U.send.toExecution.realizes,
    U.response.toExecution.realizes,U.verifier.toExecution.realizes,
    fun a => (U.random a).toExecution.realizes,U.width.toExecution.realizes,
    ⟨U.replay.nand,U.replay.correct,U.replay.toExecution.wires⟩⟩

theorem commitment_iff : Commitment P ↔ CircuitHonest.Honest P :=
  ⟨fun ⟨C⟩ => C.original,commitment⟩

theorem argument_iff : Argument P D ↔ CircuitHonest.Argument P D :=
  ⟨fun ⟨U⟩ => U.original,argument⟩

/-- Every valid witness has a successful translation. Both the online
and replay circuits return the same full record with final bit true for
all choices of sender, receiver, rank and challenge tapes. -/
theorem ArgumentCode.accepts (U : ArgumentCode P D) (ok : PerfectlyCorrect P)
    (n : ℕ) {x w : Message} (hw : R x w) :
    ∃ z : Translation D, z.n = n ∧ z.x = x ∧ z.w = w ∧
      ∀ q : Repetitions P D, q.sample = z →
        U.repeated q = U.replay.measure q ∧
        U.replay.measure q =
          PMF.pure (fields (fun i => wire (play q.sample (q.coins i))) ++ [true]) := by
  obtain ⟨z,e,a,b,_⟩ := U.reduction.witness_order n hw
  refine ⟨z,e,a,b,fun q eq => ⟨U.online_eq_static q,?_⟩⟩
  rw [← U.online_eq_static q]
  apply U.complete q ok
  rw [eq,a,b]
  exact hw

theorem constructed (hf : Secure f) : Commitment (protocol hf) :=
  commitment (CircuitHonest.honest hf)

theorem compiled (hf : Secure f) (D : Compiler R) : Argument (protocol hf) D :=
  argument (CircuitHonest.argument hf D)

end
end OwfCommit.FrontierCircuit.Honest
