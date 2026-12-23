import V19SourceHiding
import V19NodeProtocol

/-! The selected v19 source supplies the local induction base on the same
unpadded tape and fresh seed used by the native sender. -/
namespace OwfCommit.V19SourceProtocol

open ClassicalInteraction InteractiveHashing InterleavedHiding NativeHonestTree NativeNodeHiding
open NativeSubtreeHiding (WireWord)
open V19Parameters V19SourceHiding
open scoped Classical

noncomputable section

/-- Keep the original source secret on the tape and sample only the node's
fresh independent seed beside it. -/
def seededPrior {n : ℕ} (S : NodeSpec) (p : Bits n → ℝ) : Bits n × Bits S.seedWidth → ℝ :=
  fun x => p x.1 / Fintype.card (Bits S.seedWidth)

def inputRead {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) (N : ℕ)
    (normal : output n 0 < n) : (second : Bool) → Bits n → Bits (source A N normal second).inputWidth
  | false => paddedImage f
  | true => paddedInput n d

/-- The isolated source protocol with the wire alphabet of its enclosing
subtree and the source secret represented at its original width. -/
def protocol {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) (N : ℕ)
    (normal : output n 0 < n) (second : Bool) (bound : ℕ) :
    Protocol (Bits n × Bits (source A N normal second).seedWidth)
      (Bits (source A N normal second).outputWidth) (WireWord bound) :=
  V19NodeProtocol.nativeOn (source A N normal second) (fun x => (inputRead A N normal second x.1, x.2))

private theorem seededPrior_push {n : ℕ} (S : NodeSpec) (encode : Bits n → Bits S.inputWidth)
    (p : Bits n → ℝ) :
    push (fun x : Bits n × Bits S.seedWidth => (encode x.1, x.2)) (seededPrior S p) =
      V19NodeProtocol.prior S (push encode p) := by
  funext target
  obtain ⟨y,g⟩ := target
  simp only [push, seededPrior, V19NodeProtocol.prior, Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single g]
  · by_cases eq : encode x = y <;> simp [eq]
  · intro seed _ ne
    simp [ne]
  · simp

/-- Standalone phase-one hiding on the selected cover of the original OWF. -/
theorem first_attains {n d bound : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (room : 1 ≤ bound) {g : ℝ}
    (h : (protocol A N normal false bound).Attains
      (seededPrior (source A N normal false) (uniformOn (coverSet (SourceBucket.first f A.bucket)))) g) :
    g ≤ weakRate (output n 0) := by
  let S := source A N normal false
  let p := uniformOn (coverSet (SourceBucket.first f A.bucket))
  have overlap : 1 / (n : ℝ) ≤ SourceBucket.uniformMass
      (fun x => SourceBucket.first (paddedImage f) A.bucket x ∧ SourceBucket.second (paddedImage f) A.bucket x) := by
    simpa only [first_padded, second_padded] using selected_overlap A normal
  have admissible := sourceFirstPrior_admissible S (paddedImage f) (Nat.zero_lt_of_lt normal)
    (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n) (first_width A N normal) overlap
  erw [sourceFirstPrior, first_cover_padded f (t := A.bucket)] at admissible
  obtain ⟨nonneg, mass, slack⟩ := admissible
  exact V19NodeProtocol.nativeOn_attains (bound := bound) room S (output_pos n 0) (push (paddedImage f) p)
    nonneg mass slack (fun x : Bits n × Bits S.seedWidth => (paddedImage f x.1, x.2))
    (seededPrior S p) (seededPrior_push S (paddedImage f) p) g h

/-- Standalone phase-two hiding after any positive first opening on the
selected second cover, retaining the original secret and resampling its seed. -/
theorem second_attains {n d bound : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (room : 1 ≤ bound)
    (y : Bits (inputWidth n d)) (seed : Bits (source A N normal false).seedWidth)
    (t : PublicTranscript (source A N normal false).challenges (output n 0)) (i : Bits (output n 0))
    {messages : Finset Message} (Q : ReplyPolicy messages) (pre : Transcript)
    (support : 0 < ∑ x, openingWeight A N normal y seed t i Q pre x) {g : ℝ}
    (h : (protocol A N normal true bound).Attains
      (seededPrior (source A N normal true) (normalize (openingWeight A N normal y seed t i Q pre))) g) :
    g ≤ weakRate (output n 0) := by
  let S := source A N normal true
  obtain ⟨v, _, heavy, posterior⟩ := openingPosterior A N normal y seed t i Q pre support
  erw [posterior] at h
  let p := uniformOn (sourceFiber f v)
  let encode := paddedInput n d
  obtain ⟨nonneg, mass, slack⟩ := sourceSecondFiberPrior_admissible S f v encode A.inRange heavy (second_width A N normal)
  exact V19NodeProtocol.nativeOn_attains (bound := bound) room S (output_pos n 0) (push encode p)
    nonneg mass slack (fun x : Bits n × Bits S.seedWidth => (encode x.1, x.2))
    (seededPrior S p) (seededPrior_push S encode p) g h

/-- Source job inputs are the actual padded image and padded preimage
used by the native sender in phases one and two. -/
theorem decode_source_word {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (second : Bool) (x : Bits n) :
    decodeBits (source A N normal second).inputWidth
      (if second then pad (inputWidth n d) x else image f (pad (inputWidth n d) x)) =
      some (inputRead A N normal second x) := by
  cases second
  · exact decodeBits_image_pad f x
  · exact decodeBits_pad (Nat.le_max_left n d) x

/-- The isolated source protocol agrees pointwise with the actual sender at
each elapsed local exchange prefix, including malformed replies. -/
theorem observe_source {n d bound : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (second : Bool)
    (fits : 7 * (source A N normal second).inputWidth ≤ bound)
    (x : Bits n) (s : Bits (source A N normal second).seedWidth) (wire : Transcript) :
    V19NodeProtocol.observe (x,s) (protocol A N normal second bound) (V19NodeProtocol.flattenWire wire) =
      V19NodeProtocol.readProgress ((source A N normal second).label (inputRead A N normal second x) s)
        ((source A N normal second).localRun (inputRead A N normal second x) s wire) :=
  V19NodeProtocol.observe_nativeOn (source A N normal second) fits _ (x,s) wire

/-- At the active source's elapsed prefix, the scheduled sender issues the
same messages and appends the same private index to its native job log. -/
theorem run_source_prefix {n d bound : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
    (N : ℕ) (normal : output n 0 < n) (second : Bool)
    (fits : 7 * (source A N normal second).inputWidth ≤ bound)
    (x : Bits n) (s : Bits (source A N normal second).seedWidth) (id : ℕ)
    (jobs : List Job) (done : List Done) (wire : Transcript)
    (elapsed : wire.length ≤ (source A N normal second).rounds) :
    let S := source A N normal second
    let word := if second then pad (inputWidth n d) x else image f (pad (inputWidth n d) x)
    let job : Job := ⟨id,S,.source word,s⟩
    match V19NodeProtocol.observe (x,s) (protocol A N normal second bound) (V19NodeProtocol.flattenWire wire) with
    | .send msg => run (job :: jobs) done wire = .send msg
    | .abort => run (job :: jobs) done wire = .abort
    | .done i => ∃ r : HonestOpening.NodeRecord, r.index = List.ofFn i ∧
      run (job :: jobs) done wire = run jobs (done ++ [⟨id,r⟩]) [] := by
  dsimp only
  rw [observe_source A N normal second fits]
  rw [run]
  simp only [Input.read, Option.bind_some]
  erw [decode_source_word A N normal second x, List.take_of_length_le elapsed]
  cases progress : (source A N normal second).localRun (inputRead A N normal second x) s wire with
  | send msg => simp [V19NodeProtocol.readProgress, progress]
  | abort => simp [V19NodeProtocol.readProgress, progress]
  | complete t =>
    simp only [progress, V19NodeProtocol.readProgress, List.drop_of_length_le elapsed]
    exact ⟨(source A N normal second).record (inputRead A N normal second x) s t, rfl, rfl⟩

end
end OwfCommit.V19SourceProtocol
