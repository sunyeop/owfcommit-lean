import OwfCommit.Transcripts.Encoding.Codec
import OwfCommit.Transcripts.Simulation.Log

/-!
# Bounding the size of a complete event record

A budget is a witness that the instrument family has a single expansion
for all monitors with every path fitting the specified capacity. Private
random draws, path labels and Kraus indices consume no space in this log.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge ClassicalInteraction InstrumentComposition
open SequentialVerifier
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {d s t : ℕ} {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]

def Within (J : Family Ω d) (z : Ω) (B : ℕ) : Prop :=
  ∃ L : Paths J z, ∀ i, (encode (L.events i)).length ≤ B

namespace Within

theorem mono {J : Family Ω d} {z : Ω} (h : Within J z s) (le : s ≤ t) : Within J z t := by
  obtain ⟨L,fit⟩ := h
  exact ⟨L,fun i => (fit i).trans le⟩

theorem one (I : Instrument Ω d) (event : Ω → Event) (z : Ω)
    (fit : (packet (event z)).length ≤ s) :
    Within (d := d) (fun _ δ => monitor (fun o => δ (event o)) I) z s := by
  refine ⟨Paths.one I event z,fun _ => ?_⟩
  change (encode [event z]).length ≤ s
  simpa only [encode_cons,encode_nil,List.append_nil] using fit

theorem bind {I : Family Ω d} {K : Ω → Family Ξ d} {z : Ξ}
    (first : ∀ o, Within I o s) (next : ∀ o, Within (K o) z t) :
    Within (d := d) (fun m δ => thenBranch (I m δ) (fun o => K o m δ)) z (s+t) := by
  unfold Within at first next
  choose A ha using first
  choose B hb using next
  refine ⟨Paths.bind A B,?_⟩
  rintro ⟨o,i,j⟩
  change (encode ((A o).events i ++ (B o).events j)).length ≤ _
  rw [encode_append,List.length_append]
  exact Nat.add_le_add (ha o i) (hb o j)

theorem mix {K : Ω → Family Ξ d} {z : Ξ} (μ : PMF Ω)
    (next : ∀ o, Within (K o) z t) :
    Within (d := d) (fun m δ => InstrumentComposition.mix μ (fun o => K o m δ)) z t := by
  unfold Within at next
  choose A ha using next
  exact ⟨Paths.mix μ A,fun i => ha i.1 i.2⟩

theorem hit {I : Family Unit d} (ok : Within I () t) :
    Within (d := d) (fun m δ => mark true (I m δ)) true t := by
  obtain ⟨L,h⟩ := ok
  exact ⟨Paths.hit L,h⟩

theorem miss (I : Family Unit d) :
    Within (d := d) (fun m δ => mark false (I m δ)) true t :=
  ⟨Paths.miss I,fun i => Empty.elim i⟩

theorem collect {I : Ω → Family Ξ d} {z : Ξ} {J : Family Unit d}
    (parts : ∀ o, Within (I o) z t)
    (eq : ∀ m (δ : Update m) {r} (σ : JointOperator (d*m) r),
      (J m δ).branch () σ = ∑ o, (I o m δ).branch z σ) :
    Within J () t := by
  unfold Within at parts
  choose A ha using parts
  exact ⟨Paths.collect A eq,fun i => ha i.1 i.2⟩

theorem seq {I J : Family Unit d} (h : Within I () s) (k : Within J () t) :
    Within (d := d) (fun m δ => thenDo (I m δ) (J m δ)) () (s+t) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := k
  refine ⟨Paths.seq A B,fun p => ?_⟩
  change (encode (A.events p.1 ++ B.events p.2)).length ≤ _
  rw [encode_append,List.length_append]
  exact Nat.add_le_add (ha _) (hb _)

theorem rounds {α : Type} {I : α → Family Unit d}
    (step : ∀ i, Within (I i) () t) (ls : List α) :
    Within (d := d) (fun m δ => sequence (ls.map (fun i => I i m δ))) () (ls.length*t) := by
  induction ls with
  | nil => exact ⟨Paths.identity d,fun _ => Nat.zero_le _⟩
  | cons i ls ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact seq (step i) ih

end Within
end
end OwfCommit.TranscriptBuffer
