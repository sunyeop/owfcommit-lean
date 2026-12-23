import V19TreeCandidates
import V19SourceHeavy

/-! Root candidates read the protected source log, the first tree wire,
and the packet at the selected native mask. -/
namespace OwfCommit.V19MaskCandidates

open NativeTape.Reader NativeHonestTree NativeSenderOpening
open scoped Classical
noncomputable section

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : V19Grid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) (normal : (V19Grid.schedule K f).normal n = true)
private abbrev A := V19Grid.schedule K f
variable (i : Fin ((A K f).copies.count n))

/-- The prefix saved at this source boundary stays fixed throughout the
parent jobs and the mask exchange. -/
def sourceWire (t : Transcript) : Transcript :=
  (t.drop (i.val * (A K f).copies.span n)).take (V19SourceClock.sourceRounds K f n normal i)

theorem protected_append (t suffix : Transcript)
    (reached : V19SourceClock.boundary K f n normal i ≤ t.length) :
    sourceWire K f n normal i (t ++ suffix) = sourceWire K f n normal i t := by
  let off := i.val * (A K f).copies.span n
  let count := V19SourceClock.sourceRounds K f n normal i
  change off + count ≤ t.length at reached
  have past : off ≤ t.length := by omega
  have enough : count ≤ (t.drop off).length := by rw [List.length_drop]; omega
  change ((t ++ suffix).drop off).take count = (t.drop off).take count
  rw [List.drop_append,Nat.sub_eq_zero_of_le past,List.drop_zero,List.take_append,
    Nat.sub_eq_zero_of_le enough,List.take_zero,List.append_nil]

def cut (slack : ℕ) : ℕ :=
  ((V19Grid.thresholdAt K f n ((V19Grid.normal_iff K f n).mp normal)
    (((A K f).copies.pair n i).1)).1.val + 1) + slack

def heavyLeaf (slack : ℕ) (_ : ℕ) (_ : HonestOpening.NodeRecord) (y : Message) : Prop :=
  ∃ v : Bits (d n), V19Parameters.pad (V19Parameters.inputWidth n (d n)) v = y ∧
    V19SourceHeavy.heavy (f n) (cut K f n normal i slack) v

def heavyTable {sites indices : ℕ} (slack : ℕ) (t : Transcript) :
    Fin sites → Fin indices → Finset (Bits (d n)) :=
  let shape := V19SourceClock.shape K f n normal i
  V19SourceHeavy.table (f n) (cut K f n normal i slack) (firstSources shape)
    (V19TreeCandidates.nodeWire shape (sourceWire K f n normal i t))

variable {T sites padded estimates seeds indices fingerprints : ℕ}
def saved (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (t : Transcript) (raw : V19RawSource.Raw T padded estimates seeds indices fingerprints) :
    ℕ → Finset Message :=
  V19LoggedCandidates.fromLog (firstSources (V19SourceClock.shape K f n normal i))
    (heavyTable (sites := sites) K f n normal i slack t) fingerprint raw

theorem saved_append (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : V19RawSource.Raw T padded estimates seeds indices fingerprints) (t suffix : Transcript)
    (reached : V19SourceClock.boundary K f n normal i ≤ t.length) :
    saved (sites := sites) K f n normal i slack fingerprint (t ++ suffix) raw =
      saved (sites := sites) K f n normal i slack fingerprint t raw := by
  simp only [saved,heavyTable,protected_append K f n normal i t suffix reached]

theorem saved_card (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : V19RawSource.Raw T padded estimates seeds indices fingerprints) (t : Transcript) (id : ℕ) :
    (saved (sites := sites) K f n normal i slack fingerprint t raw id).card ≤ 1 :=
  V19LoggedCandidates.card_le_one _ _ _

private abbrev Source := V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites

/-- This function has the candidate argument type of the operational pre-root mean. -/
def atMask {C : Circuit} {W : ℕ} (positive : 1 ≤ n) (slack : ℕ)
    (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (p : V19PostMaskCut.Masked C (V19OrderedRecorder.Memory F (A K f) n W
      (Source (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
        (indices := indices) (fingerprints := fingerprints) (sites := sites)))) :
    Finset (Bits (F.width n)) :=
  V19TreeCandidates.masked K f n normal i positive
    (p.transcript.drop (i.val * (A K f).copies.span n)) p.packet
    (saved (sites := sites) K f n normal i slack fingerprint p.transcript
      (V19RawSource.erase (p.memory.sources i)))

end
end OwfCommit.V19MaskCandidates
