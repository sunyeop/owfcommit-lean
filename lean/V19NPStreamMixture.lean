import V19NPStreamDensity

/-! Sample the selected edge on the generator register, then use a single
external send and opening operation with the reached classical frame. -/
namespace OwfCommit.V19NPStreamMixture

open Matrix ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open HamiltonianProtocol NativeSenderOpening V19HeavyParentInstrument V19NPOpeningAttack
open V19NPStreamSource
open scoped Classical ENNReal
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open private OwfCommit.NativeSenderOpening.run_finite from NativeSenderOpening
open private OwfCommit.ProverResponseLaw.support_map_finite from ProverResponseLaw

private theorem program_finite {X : Type} {d : ℕ} (Q : Program X d) (ρ : State d) :
    (Q.run ρ).support.Finite := by
  rw [Program.run,V19RecorderInstrument.measured,PMF.map_comp,PMF.support_map]
  exact (Set.toFinite _).image _

section Boot

variable {C : Type} {d : ℕ} (boot : Program (Option C) d) (initial : State d)
  (send : ℕ → Transcript → C → Action C d) (S : OpeningTest)
  (finish : Transcript → Option C → Preparation d S.dim)
  (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

local notation "B" => V19NPStreamSender.circuit boot initial send

/-- A live initialization starts the same local external wire execution
at its conditional state. The terminal callback reads the full control. -/
def bootValue (out : Option C × State d) : Operator S.dim :=
  out.1.elim 0 fun c =>
    V19NPPathMean.mean (run (V19NPStreamSender.localSender out.2 send c) P n live)
      (fun o => o.elim 0 (fun p => (finish p.transcript (some p.control)).apply p.state.density))

/-- The terminal operation is a fixed expectation on the boot reports,
regardless of how the boot program obtained that report and state. -/
theorem preparedDensity_boot (positive : 0 < P.rounds n) :
    preparedDensity B S finish P n live =
      V19NPPathMean.mean (boot.run initial) (bootValue send S finish P n live) := by
  calc
    _ = V19NPPathMean.mean (run B P n live) (branchDensity B S finish P n) := by
      rw [V19NPPathMean.enumerated _ (index B P n live)]
      rfl
    _ = _ := by
      rw [V19NPStreamSender.run_eq boot initial send P n live positive,V19NPPathMean.bind]
      · apply congrArg (V19NPPathMean.mean (boot.run initial))
        funext ⟨out,ρ⟩
        cases out with
        | none =>
          change V19NPPathMean.mean (PMF.pure none) (branchDensity B S finish P n) = 0
          rw [V19NPPathMean.pure]
          rfl
        | some c =>
          let L := V19NPStreamSender.localSender ρ send c
          change V19NPPathMean.mean ((run L P n live).map
            (Option.map (V19NPStreamSender.position boot initial send P n c ρ))) (branchDensity B S finish P n) = _
          rw [V19NPPathMean.map _ _ _ (OwfCommit.NativeSenderOpening.run_finite _ _ _ _ _)]
          apply congrArg (V19NPPathMean.mean _)
          funext o
          cases o <;> rfl
      · exact program_finite boot initial
      · rintro ⟨_ | c,ρ⟩ _
        · simp [PMF.support_pure]
        · exact OwfCommit.ProverResponseLaw.support_map_finite _ _
            (OwfCommit.NativeSenderOpening.run_finite _ _ _ _ _)

end Boot

/-- Look up the slot of the selected edge in the public edge order. -/
def selectedSlot {C : Type} (f : Frame C) : ℕ := (edgeOrder f.graph.vertices).idxOf f.edge

theorem selectedSlot_eq {C : Type} (f : Frame C) (slot : ℕ)
    (hit : (edgeOrder f.graph.vertices)[slot]? = some f.edge) : selectedSlot f = slot := by
  have member : f.edge ∈ edgeOrder f.graph.vertices := by simp [mem_edgeOrder]
  obtain ⟨left,left_eq⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_idxOf member)
  obtain ⟨right,right_eq⟩ := List.getElem?_eq_some_iff.mp hit
  exact ((ProtocolCost.edgeOrder_nodup f.graph.vertices).getElem_inj_iff (hi := left) (hj := right)).mp
    (left_eq.trans right_eq.symm)

section Uniform

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)

local notation "count" => V19NPGenerator.slots U gens D width A n
local notation "bits" => V19NPGenerator.coinCount U gens D width A n
local notation "Q" => V19NPStreamWire.uniformProgram U D A P n gens width
local notation "Qₑ" => V19NPStreamSource.program U D A P n gens
local notation "U₀" => V19NPStreamWire.uniformCircuit U D A P n gens width
local notation "B" => V19NPStreamWire.circuit U D A P n gens
local notation "σ" => (gens A n).initial

theorem uniformProgram_law :
    letI : NeZero count := ⟨(V19NPGenerator.slots_pos U gens D width A n).ne'⟩
    (Q).run σ = (PMF.uniformOfFintype (Fin count)).bind (fun slot => ((Qₑ) slot.val).run σ) := by
  let : NeZero count := ⟨(V19NPGenerator.slots_pos U gens D width A n).ne'⟩
  let ν (s : Fin count) := ((Qₑ) s.val).run σ
  change (Q).run σ = (PMF.uniformOfFintype _).bind ν
  rw [V19NPStreamWire.uniformProgram,V19NPStreamRounds.draw_law]
  change (PMF.uniformOfFintype (Bits bits)).bind (ν ∘ PermutationDecoder.binary bits) = _
  rw [← PMF.bind_map,V19NPGenerator.uniform_slot]
  rfl

variable (valid : PublicStop.Rule) (S : OpeningTest)
  (finish : Transcript → Option (Frame (U.Control A n)) → Preparation (gens A n).memory S.dim)

theorem fixedSlot_on_support (slot : ℕ) (positive : 0 < P.rounds n) (p : Position ((B) slot) P n)
    (present : some p ∈ (run ((B) slot) P n (valid.valid n)).support) :
    ∃ f : Frame (U.Control A n), p.control = some f ∧ selectedSlot f = slot := by
  obtain ⟨f,control,hit,_⟩ := V19NPStreamDensity.wire_frame U D A P n valid gens slot positive p present
  exact ⟨f,control,selectedSlot_eq f slot hit⟩

/-- One streamed opening with an independent uniform edge choice has the
average prepared density of the fixed-slot senders, on the same register. -/
theorem preparedDensity_uniform (positive : 0 < P.rounds n) :
    preparedDensity U₀ S finish P n (valid.valid n) =
      (count : ℝ)⁻¹ • ∑ slot : Fin count, preparedDensity ((B) slot.val) S finish P n (valid.valid n) := by
  let : NeZero count := ⟨(V19NPGenerator.slots_pos U gens D width A n).ne'⟩
  let send := V19NPStreamControl.send U A P n (d := (gens A n).memory)
  let f := bootValue send S finish P n (valid.valid n)
  calc
    _ = V19NPPathMean.mean ((Q).run σ) f := preparedDensity_boot Q σ send S finish P n _ positive
    _ = (count : ℝ)⁻¹ • ∑ slot : Fin count, V19NPPathMean.mean (((Qₑ) slot.val).run σ) f := by
      rw [uniformProgram_law,V19NPPathMean.bind]
      · simp [V19NPPathMean.mean,tsum_fintype,PMF.uniformOfFintype_apply,Finset.smul_sum]
      · exact Set.toFinite _
      · exact fun slot _ => program_finite ((Qₑ) slot.val) σ
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro slot _
      exact (preparedDensity_boot ((Qₑ) slot.val) σ send S finish P n _ positive).symm

/-- The guard only consults the reached transcript, so it commutes
with sampling the public slot on the common prover register. -/
theorem guardedPreparedDensity_uniform (positive : 0 < P.rounds n) :
    preparedDensity U₀ S (restrictToTranscript U₀ S finish) P n (valid.valid n) =
      (count : ℝ)⁻¹ • ∑ slot : Fin count,
        preparedDensity ((B) slot.val) S (restrictToTranscript ((B) slot.val) S finish) P n (valid.valid n) := by
  exact preparedDensity_uniform U D A P n gens width valid S
    (fun t c => (finish t c).restrict (fun i => S.transcript i = t)) positive

/-- Install the common terminal operation on the uniform streaming
sender. The reported frame still contains the chosen edge. -/
def guardedCircuit : Circuit := install U₀ S (restrictToTranscript U₀ S finish)

end Uniform
end
end OwfCommit.V19NPStreamMixture
