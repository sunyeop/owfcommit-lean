import V19UniformOpeningReduction
import V19OpeningMachineWidth

/-! A saved strict edge prefix can be reached even when a later edge always
aborts. Bound its encoded fields at the point of the external receiver call. -/
namespace OwfCommit.V19OpeningPrefixWidth
open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol RelationExecution
open ProverInstruments V19NPCodecBounds V19NPReachableRows SequentialSoundness
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19NPCodecBounds.commit_invariant OwfCommit.V19NPCodecBounds.commit_preserves
  OwfCommit.V19NPCodecBounds.prefix_preserves OwfCommit.V19NPCodecBounds.exchange_count
  OwfCommit.V19NPCodecBounds.exchange_words OwfCommit.V19NPCodecBounds.action_report from V19NPCodecBounds
open private OwfCommit.V19NPStreamSource.fixedProcess OwfCommit.V19NPStreamSource.initialState from V19NPStreamSource
open private OwfCommit.V19NPRowCodec.binary_width_le from V19NPRowCodec

structure Fields {C : Type} (codec : V19NPRowCodec.ControlCodec C) (row : Row C)
    (statement vertices repetitions memory rounds message control : ℕ) : Prop where
  string : row.statement.length ≤ statement
  graph : row.graph.vertices ≤ vertices
  round : row.repetition < repetitions
  dim : row.dim = memory
  count : ∀ e, (row.commitments e).length ≤ rounds
  words : ∀ e, Fits message (row.commitments e)
  controller : (codec.encode row.control).length ≤ control

theorem Fields.encode {C : Type} {codec : V19NPRowCodec.ControlCodec C} {row : Row C}
    {statement vertices repetitions memory rounds message control : ℕ}
    (H : Fields codec row statement vertices repetitions memory rounds message control) :
    (V19NPRowCodec.encode codec row).length ≤ addressWidth statement vertices repetitions
      (Nat.clog 2 (memory+1)) rounds message control := by
  refine (V19NPRowCodec.encode_bound codec row rounds message H.count H.words).trans ?_
  have graph := OwfCommit.V19NPRowCodec.binary_width_le H.graph
  have round := OwfCommit.V19NPRowCodec.binary_width_le H.round.le
  have string := H.string
  have verticesBound := H.graph
  have controlBound := H.controller
  unfold addressWidth
  rw [H.dim]
  gcongr

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)
local notation "I" => V19NPGenerator.install U gens
local notation "V" => V19NPGenerator.vertices U gens D lengths A n
local notation "pr" => fun (q : V19NPPreEdge.Checkpoint I D A n) =>
  (⟨q.statement,q.graph,q.repetition,q.earlier,q.control,q.dim⟩ : Row (U.Control A n))

theorem local_fields (W : V19NPEncodedProgram.Widths (U.Control A n))
    (wires : WireBounds U D A P n gens W.message) (controls : ControlBounds U D A P n gens W.codec W.control)
    (sample : FalseSample R) (sampled : sample ∈ (gens A n).law.support)
    (slot j : ℕ) (early : j < logSquaredRounds n) (start : U.Control A n × State sample.prover.dim)
    (previous : some start ∈ ((OwfCommit.V19NPStreamSource.fixedProcess I D A P n sample.statement sample.prover).run j).support)
    (q : V19NPPreEdge.Checkpoint I D A n)
    (reached : some q ∈ (V19NPPreEdge.localPrior I D A P n sample slot j ⟨sample.prover.dim,start⟩).support) :
    Fields W.codec ((pr) q) (gens A n).width V (logSquaredRounds n) (gens A n).memory (P.rounds n)
      W.message W.control ∧ q.remaining.length ≤ V^2 := by
  let G := D.target n sample.statement
  let C := U.circuits A P n sample.statement G sample.prover.dim
  let good := fun s : U.Control A n × State sample.prover.dim => (W.codec.encode s.1).length ≤ W.control
  have send : ∀ k e earlier tr s msg next, good s → some (msg,next) ∈ (C.toProver.send k e earlier tr s).support →
      good next := by
    intro k e earlier tr s msg next narrow hit
    obtain ⟨o,reported⟩ := OwfCommit.V19NPCodecBounds.action_report (C.send k e earlier tr s.1) s.2 msg next hit
    exact controls.send sample sampled k e earlier tr s.1 o msg next.1 narrow reported
  have answer : ∀ k tr b s msg next, good s → some (msg,next) ∈ (C.toProver.answer k tr b s).support → good next := by
    intro k tr b s msg next narrow hit
    obtain ⟨o,reported⟩ := OwfCommit.V19NPCodecBounds.action_report (C.answer k tr b s.1) s.2 msg next hit
    exact controls.answer sample sampled k tr b s.1 o msg next.1 narrow reported
  have input : good (U.start A n sample.statement G,OwfCommit.V19NPStreamSource.initialState sample.prover) :=
    controls.start sample sampled
  have startOk := OwfCommit.V19NPCodecBounds.prefix_preserves P n C.toProver good send answer
    (WireSoundness.verifier P n G) _ input j start previous
  have graphBound := V19NPUniformCosts.generator_graph_bound U D A n gens lengths sample sampled
  rw [V19NPPreEdge.localPrior] at reached
  split at reached
  · simp at reached
  · rw [PMF.mem_support_map_iff] at reached
    obtain ⟨out,path,eq⟩ := reached
    rcases out with _ | ⟨row,stop⟩
    · cases eq
    · cases Option.some.inj eq
      let keep (t : Transcript) : Prop := t.length ≤ P.rounds n ∧ Fits W.message t
      have all := OwfCommit.V19NPCodecBounds.commit_invariant P n C.toProver j keep (by
        intro e earlier r s t next hit
        refine ⟨?_,?_⟩
        · simpa only [List.length_nil,zero_add] using
            (OwfCommit.V19NPCodecBounds.exchange_count P n C.toProver j e earlier r _ [] t s next hit).le
        · apply OwfCommit.V19NPCodecBounds.exchange_words P n C.toProver j e earlier r W.message _
            (wires.reply r) _ [] t s next (by simp [Fits]) hit
          intro tr z msg z' hit'
          obtain ⟨i,report⟩ := OwfCommit.V19NPCodecBounds.action_report (C.send j e earlier tr z.1) z.2 msg z' hit'
          exact wires.send sample sampled j e earlier tr z.1 i msg z'.1 report)
        _ _ row start stop (fun _ _ => by simp [keep,Fits]) path
      refine ⟨⟨(gens A n).length_le sampled,graphBound,early,
        V19NPEncodedProgram.generated_dimension _ sample sampled,fun e => (all e).1,fun e => (all e).2,
        OwfCommit.V19NPCodecBounds.commit_preserves P n C.toProver good send j _ _ row start stop startOk path⟩,?_⟩
      rw [List.length_drop]
      exact (Nat.sub_le _ _).trans ((ProtocolCost.edgeOrder_length _).le.trans
        ((ProtocolCost.card_edges_le _).trans (Nat.pow_le_pow_left graphBound 2)))

end
end OwfCommit.V19OpeningPrefixWidth
