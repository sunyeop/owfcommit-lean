import V19OpeningMachineSender
import V19NPStreamMixture

/-! A supported measured boot report retains the original selected
checkpoint. Recover its generated instance, prior repetition, and typed
prefix state without imposing assumptions on later edge acceptance. -/
namespace OwfCommit.V19OpeningMachineReachable

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open GraphInteraction HamiltonianProtocol SequentialSoundness V19NPStreamSource
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.V19NPCodecBounds.selected_live from V19NPCodecBounds
open private OwfCommit.V19NPStreamSource.prefix_packed
  OwfCommit.V19NPStreamSource.packMemory OwfCommit.V19NPStreamSource.fixedProcess from V19NPStreamSource

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)

local notation "I" => V19NPGenerator.install U gens
local notation "dim" => (gens A n).memory
local notation "initial" => (gens A n).initial
local notation "slots" => V19NPGenerator.slots U gens D lengths A n
local notation "boot" => V19OpeningCoinExecution.source U D A P n gens lengths
local notation "Checkpoint" => V19NPPreEdge.Checkpoint I D A n

/-- A supported boot frame has a generated source, a supported prior
state in that source's dimension, and the original selected checkpoint. -/
theorem boot_checkpoint {frame : Frame (U.Control A n)} {ρ : State dim}
    (arrives : (some frame,ρ) ∈ ((boot).run initial).support) :
    ∃ slot : Fin slots, ∃ sample ∈ (gens A n).law.support, ∃ j < logSquaredRounds n,
      ∃ start : U.Control A n × State sample.prover.dim, ∃ q : Checkpoint,
        some start ∈ ((OwfCommit.V19NPStreamSource.fixedProcess I D A P n sample.statement sample.prover).run j).support ∧
        some q ∈ (V19NPPreEdge.localPrior I D A P n sample slot.val j ⟨sample.prover.dim,start⟩).support ∧
        fromCheckpoint I D A n q = (frame,⟨dim,ρ⟩) ∧
        (edgeOrder frame.graph.vertices)[slot.val]? = some frame.edge ∧
        frame.remaining = (edgeOrder frame.graph.vertices).drop (slot.val+1) := by
  let : NeZero slots := ⟨(V19NPGenerator.slots_pos U gens D lengths A n).ne'⟩
  rw [V19OpeningCoinExecution.source_run,V19NPStreamMixture.uniformProgram_law,
    PMF.mem_support_bind_iff] at arrives
  obtain ⟨slot,_,picked⟩ := arrives
  have observed : some (frame,⟨dim,ρ⟩) ∈
      (((V19NPStreamSource.program U D A P n gens slot.val).run initial).map readout).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(some frame,ρ),picked,rfl⟩
  rw [V19NPStreamSource.program_law,PMF.mem_support_map_iff] at observed
  obtain ⟨out,prior,reported⟩ := observed
  rcases out with _ | q
  · cases reported
  · have same := Option.some.inj reported
    have scheduled := V19NPPreEdge.prior_support_schedule I D A P n slot.val q prior
    have frameEq : (fromCheckpoint I D A n q).1 = frame := congrArg Prod.fst same
    have shape : (edgeOrder frame.graph.vertices)[slot.val]? = some frame.edge ∧
        frame.remaining = (edgeOrder frame.graph.vertices).drop (slot.val+1) := by
      rw [← frameEq]
      exact scheduled
    rw [V19NPPreEdge.prior,PMF.mem_support_bind_iff] at prior
    obtain ⟨sample,generated,present⟩ := prior
    have noFallback : some q ∉ (PMF.pure (none : Option Checkpoint)).support := by simp
    obtain ⟨j,within,st,reached,selected⟩ :=
      OwfCommit.V19NPCodecBounds.selected_live
        ((I).machines.sampleRun D WireSoundness.verifier A P n sample) (PMF.pure none)
        (V19NPPreEdge.localPrior I D A P n sample slot.val) (some q) noFallback _ present
    rw [OwfCommit.V19NPStreamSource.prefix_packed I D A P n sample j,PMF.mem_support_map_iff] at reached
    obtain ⟨priorState,typed,packed⟩ := reached
    rcases priorState with _ | start
    · cases packed
    · have startEq : OwfCommit.V19NPStreamSource.packMemory I A n start = st := Option.some.inj packed
      subst st
      exact ⟨slot,sample,generated,j,within,start,q,typed,selected,same,shape⟩

section Reached

open NativeSenderOpening

open private OwfCommit.V19NPStreamSender.localRun from V19NPStreamSender
open private OwfCommit.V19NPStreamDensity.local_frame from V19NPStreamDensity

variable (valid : PublicStop.Rule)
local notation "send" => V19NPStreamControl.send U A P n (d := dim)
local notation "sender" => V19OpeningCoinExecution.sender U D A P n gens lengths

/-- A reached live position descends from a supported boot report and
retains its graph metadata. Only the native control field can change. -/
theorem reached_boot {k : ℕ} (p : Position sender P n)
    (reached : Reached sender P n (valid.valid n) (k+1) p) :
    ∃ frame : Frame (U.Control A n), ∃ ρ : State dim,
      ∃ q : Position (V19NPStreamSender.localSender ρ send frame) P n,
        (some frame,ρ) ∈ ((boot).run initial).support ∧
        Reached (V19NPStreamSender.localSender ρ send frame) P n (valid.valid n) (k+1) q ∧
        p = V19NPStreamSender.position boot initial send P n frame ρ q ∧
        q.control = {frame with control := q.control.control} := by
  have live := (reached_iff_support _ _ _ _ _ p).mp reached
  change some p ∈ ((process (V19NPStreamSender.circuit boot initial send) P n (valid.valid n)).run (k+1)).support at live
  rw [V19NPStreamSender.run_succ,PMF.mem_support_bind_iff] at live
  obtain ⟨⟨out,ρ⟩,initialized,live⟩ := live
  rcases out with _ | frame
  · simp [OwfCommit.V19NPStreamSender.localRun] at live
  · simp only [OwfCommit.V19NPStreamSender.localRun,Option.elim_some,PMF.mem_support_map_iff] at live
    obtain ⟨out,supported,hit⟩ := live
    rcases out with _ | q
    · cases hit
    · have positionEq : V19NPStreamSender.position boot initial send P n frame ρ q = p := Option.some.inj hit
      have reachedLocal := (reached_iff_support _ _ _ _ _ q).mpr supported
      exact ⟨frame,ρ,q,initialized,reachedLocal,positionEq.symm,
        OwfCommit.V19NPStreamDensity.local_frame U A P n valid frame ρ reachedLocal⟩

end Reached

section LocalControl

open NativeSenderOpening

variable {R : Relation} (A : V19SharedOpeningProgram.Program R) (P : BitProtocol) (n d : ℕ)
  (live : Transcript → Bool) (frame : Frame Message) (ρ : State d)

local notation "U" => V19SharedOpeningProgram.uniformFamily R
local notation "B" => V19NPStreamSender.localSender ρ (V19NPStreamControl.send U A P n) frame

/-- Every reached positive-round control is a fresh report of the bounded
native observer. The boot frame's original control needs its own bound. -/
theorem reached_control {k : ℕ} (p : Position B P n)
    (reached : Reached B P n live (k+1) p) :
    p.control.control.length ≤ (V19SharedOpeningProgram.guarded A.observer).fuel n := by
  cases reached with
  | @next _ prev _ before a weight transition =>
    let Q : Action Message d := V19NPStreamSource.send U A P n prev.control prev.transcript prev.control.control
    let i : Fin Q.outcomes := a
    have reported : NativeSenderOpening.report B P n prev k a =
        (Q.report i).map (fun (m,c) => (m,{prev.control with control := c},Q.posterior prev.state i)) := by
      change (((Q.report i).map _).map _) = _
      rw [Option.map_map]
      rfl
    change reply B P n live prev (NativeSenderOpening.report B P n prev k a) = some p at transition
    rw [reported] at transition
    rcases seen : Q.report i with _ | ⟨message,c⟩
    · rw [seen] at transition
      cases transition
    · rw [seen] at transition
      by_cases ok : live (exchange B P n prev message) = true
      · have arrives : (⟨prev.tape,exchange B P n prev message,{prev.control with control := c},
            Q.posterior prev.state i⟩ : Position B P n) = p :=
          Option.some.inj (by simpa [reply,ok] using transition)
        let command := V19OpeningLiveSend.graphQuery n d prev.control prev.transcript
        let loaded := V19SharedOpeningProgram.adaptivePhysical A.toHardware n d command
        have size := V19SharedOpening.Word.send_length loaded.1
          (V19SharedOpeningProgram.guarded A.observer) n loaded.2 i seen
        simpa only [← arrives] using size.2
      · simp [reply,ok] at transition

end LocalControl
end
end OwfCommit.V19OpeningMachineReachable
