import OwfCommit.Transcripts.Simulation.Paths
import Mathlib.Data.List.Infix

/-!
# A lossless finite log for all public paths

A finite prefix table suffices for every list of events in a fixed finite
support. This construction is for the finite-dimensional view. In
particular, it makes no polynomial-time claim for enumerating the table.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction Matrix
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

variable {d m r : ℕ} {Ω : Type} [Fintype Ω]

structure Log where
  width : ℕ
  initial : Fin width
  update : Update width
  decode : Fin width → List Event

namespace Log

def prefixes (U : Finset (List Event)) : Finset (List Event) :=
  insert [] (U.biUnion fun w => w.inits.toFinset)

private theorem mem_prefixes {U : Finset (List Event)} {p t : List Event}
    (ok : p ++ t ∈ U) : p ∈ prefixes U := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨p ++ t,ok,List.mem_toFinset.mpr
    ((List.mem_inits p (p ++ t)).mpr ⟨t,rfl⟩)⟩

variable (U : Finset (List Event))

private abbrev states := ↥(prefixes U)
private def index := Fintype.equivFin (states U)

private def decodeState (i : Fin (Fintype.card (states U))) : List Event := ((index U).symm i).val

private def encodeState (w : List Event) : Fin (Fintype.card (states U)) :=
  if h : w ∈ prefixes U then index U ⟨w,h⟩
  else index U ⟨[],Finset.mem_insert_self _ _⟩

private theorem decode_encode (w : List Event) (h : w ∈ prefixes U) :
    decodeState U (encodeState U w) = w := by
  simp [decodeState,encodeState,h]

/-- Append only to the log. The table is chosen before the input state
and can contain the support for every possible valid witness. -/
abbrev table : Log where
  width := Fintype.card (states U)
  initial := encodeState U []
  update e i := encodeState U (decodeState U i ++ [e])
  decode := decodeState U

private theorem suffix (p t : List Event) (ok : p ++ t ∈ U) :
    feed (table U).update (encodeState U p) t = encodeState U (p ++ t) := by
  induction t generalizing p with
  | nil => rw [List.append_nil]; rfl
  | cons e rest ih =>
    have he : (table U).update e (encodeState U p) = encodeState U (p ++ [e]) := by
      simp only [table,decode_encode U p (mem_prefixes ok)]
    change feed (table U).update ((table U).update e (encodeState U p)) rest = _
    rw [he, ih (p ++ [e]) (by simpa using ok)]
    rw [List.append_assoc]; rfl

/-- Every possible event is preserved in order, without a truncation
or a collision between two different lists in the support. -/
theorem table_correct {w : List Event} (ok : w ∈ U) :
    (table U).decode (feed (table U).update (table U).initial w) = w := by
  change decodeState U (feed (table U).update (encodeState U []) w) = w
  rw [suffix U [] w (by simpa using ok), List.nil_append]
  exact decode_encode U w (mem_prefixes (t := []) (by simpa using ok))

end Log

theorem sector_sum {ι : Type} (s : Finset ι) (σ : ι → JointOperator (d*m) r) (a b : Fin m) :
    sector a b (∑ i ∈ s, σ i) = ∑ i ∈ s, sector a b (σ i) := by
  simp only [sector,Matrix.mul_sum,Matrix.sum_mul]

theorem attach_sum {ι : Type} (s : Finset ι) (ρ : ι → JointOperator d r) (a : Fin m) :
    attach a (∑ i ∈ s, ρ i) = ∑ i ∈ s, attach a (ρ i) := by
  simp only [attach,Matrix.mul_sum,Matrix.sum_mul]

theorem sector_ext {σ τ : JointOperator (d*m) r}
    (h : ∀ a b : Fin m, sector a b σ = sector a b τ) : σ = τ := by
  ext x y : 1
  obtain ⟨x,u⟩ := x
  obtain ⟨y,v⟩ := y
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [← sector_entry a b σ i j u v, h a b, sector_entry]

theorem classical_reassemble {σ : JointOperator (d*m) r} (h : ClassicalLog σ) :
    (∑ a : Fin m, attach a (sector a a σ)) = σ := by
  apply sector_ext
  intro a b
  rw [sector_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · by_cases e : a = b
    · simp [e,sector_attach]
    · simp [sector_attach,Ne.symm e,h a b e]
  · intro c _ ne
    simp [sector_attach, Ne.symm ne]

namespace Paths
variable {J : Family Ω d} {z : Ω} (L : Paths J z)

/-- A finite set of all event lists used in this expansion. -/
def support : Finset (List Event) := Finset.univ.image L.events

theorem events_mem (i : L.Index) : L.events i ∈ L.support :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- The complete log supports exact replay of *any* finite online
statistic while retaining the private output and the whole reference.
This also covers statistics of messages discarded by the verifier. -/
theorem replay {U : Finset (List Event)} (full : L.support ⊆ U)
    (δ : Update m) (a : Fin m) (ρ : JointOperator d r) :
    let B := Log.table U
    let σ := (J B.width B.update).branch z (attach B.initial ρ)
    (J m δ).branch z (attach a ρ) =
      ∑ b : Fin B.width, attach (feed δ a (B.decode b)) (sector b b σ) := by
  intro B σ
  dsimp only [σ]
  rw [L.law,L.law]
  simp_rw [sector_sum,attach_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let c := feed B.update B.initial (L.events i)
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · have good : B.decode c = L.events i := Log.table_correct U (full (L.events_mem i))
    simp only [sector_attach, c, B] at good ⊢
    simp [good]
  · intro b _ ne
    rw [sector_attach, ite_eq_right (fun h => ne h.1)]
    simp [attach]

end Paths
end
end OwfCommit.TranscriptBridge
