import OwfCommit.Arguments.Soundness.WireSoundness
import OwfCommit.Quantum.ResponseMeasurement

/-!
# Public packets in the selected graph round

The packet contains the graph, commitment transcripts and raw response. Under perfect
correctness the fallback packet passes only for challenge zero. Matching the packet
distributions therefore suffices to identify acceptance for either challenge.
-/
namespace OwfCommit.SelectedWire

open HamiltonianProtocol ArgumentReduction RelationExecution GraphInteraction PrefixExecution
open SequentialSoundness
noncomputable section

structure Packet where
  instanceGraph : GraphInstance
  transcripts : Commitments instanceGraph.vertices
  word : Message

def Packet.check (P : BitProtocol) (n : ℕ) (b : Bool) (q : Packet) :=
  GraphWire.checkWire P n q.instanceGraph.graph q.transcripts b q.word

def fallback (P : BitProtocol) (n : ℕ) (G : GraphInstance) (b : Bool) : PMF Packet :=
  let π := Equiv.refl (Fin G.vertices)
  (PMF.uniformOfFintype (Edge G.vertices → Bits (P.senderCoins n))).bind fun s =>
      (PMF.uniformOfFintype (Edge G.vertices → Bits (P.receiverCoins n))).map fun r =>
        ⟨G,honestCommit P n G.graph π s r,
          if b then [] else GraphWire.encode (.full (honestFullResponse P n G.graph π s r))⟩

theorem fallback_check (P : BitProtocol) (hc : PerfectlyCorrect P) (n : ℕ) (G : GraphInstance)
    (b : Bool) : (fallback P n G b).map (Packet.check P n b) = PMF.pure (!b) := by
  simp only [fallback,PMF.map_bind,PMF.map_comp,Function.comp_def,Packet.check,WireSoundness.fallback P hc]
  simp
  apply PMF.map_const

def forced {σ : Type} (P : BitProtocol) (n : ℕ) (G : GraphInstance) (A : Prover σ G.vertices)
    (j : ℕ) (s : σ) (b : Bool) : PMF Packet :=
  (A.commit P n j s).bind fun
    | none => PMF.pure ⟨G,fun _ => [],[]⟩
    | some (t,s') => (A.answer j t b s').map fun answer =>
        ⟨G,t,answer.elim [] (fun q => q.1)⟩

theorem forced_check {σ} (P : BitProtocol) (n : ℕ) (G : GraphInstance) (A : Prover σ G.vertices)
    (j : ℕ) (s : σ) (b : Bool) : (forced P n G A j s b).map (Packet.check P n b) =
      (A.forced P n (WireSoundness.verifier P n G) j s b).map Option.isSome := by
  simp only [forced,Prover.forced,PMF.map_bind]
  congr 1
  funext u
  cases u with
  | none => simp [Prover.openRound,PMF.pure_map]; cases b <;> rfl
  | some k =>
    obtain ⟨t,v⟩ := k
    simp only [Prover.openRound,PMF.map_comp,Function.comp_def]
    congr 1
    funext a
    cases a with
    | none => cases b <;> rfl
    | some k =>
      obtain ⟨w,v'⟩ := k
      change GraphWire.checkWire P n G.graph t b w =
        (if GraphWire.checkWire P n G.graph t b w then some v' else none).isSome
      cases GraphWire.checkWire P n G.graph t b w <;> rfl

def select {σ α : Type} (F : Process σ) (failed : PMF α) (live : ℕ → σ → PMF α) : ℕ → PMF α
  | 0 => failed
  | j+1 => (PMF.uniformOfFintype Bool).bind fun head => if head then
      (F.run j).bind (fun
        | none => failed
        | some s => live j s)
    else select F failed live j

theorem select_check {σ α} (F : Process σ) (failed : PMF α) (live : ℕ → σ → PMF α)
    (answer : ℕ → σ → Bool → PMF Bool) (b : Bool) (test : α → Bool)
    (hf : failed.map test = PMF.pure (!b)) (ha : ∀ j s, (live j s).map test = answer j s b)
    (k : ℕ) : (select F failed live k).map test = F.selectedAgainst answer b k := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    simp only [select,Process.selectedAgainst,PMF.map_bind]
    congr 1
    funext coin
    cases coin
    · exact ih
    · simp only [ite_true,PMF.map_bind]
      congr 1
      funext o
      cases o with
      | none => exact hf
      | some s => exact ha k s

def packets {K R} (F : Machines R) (D : WitnessPreservingReduction K R)
    (A : F.Program) (P : BitProtocol) (n : ℕ) (b : Bool) : PMF Packet :=
  (F.generate A n).bind fun s =>
    let G := D.target n s.statement
    select (F.sampleRun D WireSoundness.verifier A P n s) (fallback P n G b)
      (fun j st => forced P n G (F.prover A P n s.statement G) j st b) (logSquaredRounds n)

theorem packets_check {K R} (F : Machines R) (D : WitnessPreservingReduction K R)
    (A : F.Program) (P : BitProtocol) (hc : PerfectlyCorrect P) (n : ℕ) (b : Bool) :
    (packets F D A P n b).map (Packet.check P n b) = F.selectedAgainst D WireSoundness.verifier A P n b := by
  unfold packets Machines.selectedAgainst
  rw [PMF.map_bind]
  congr 1
  funext s
  apply select_check
  · exact fallback_check P hc n _ b
  · intro j st
    exact forced_check P n _ _ j st b

def packet {d M} (L : ResponseMeasurement.Layout d M) (j : Fin d) : Packet :=
  ⟨⟨L.vertices j,L.graph j⟩, L.transcript j, L.word j⟩

/-- Equality of the public transcript and raw response distributions is
    sufficient. Projective acceptance is computed after parsing either law. -/
theorem round_accept {P n d M K R} (Q : ResponseMeasurement.Round P n d M)
    (F : Machines R) (D : WitnessPreservingReduction K R) (A : F.Program)
    (hc : PerfectlyCorrect P) (b : Bool)
    (hw : (Q.outcome b).map (packet (Q.layout b)) = packets F D A P n b) :
    Q.tests.accept b = ((F.selectedAgainst D WireSoundness.verifier A P n b) true).toReal := by
  rw [Q.accept_law, ← packets_check F D A P hc n b, ← hw,PMF.map_comp]
  rfl

end
end OwfCommit.SelectedWire
