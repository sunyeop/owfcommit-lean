import OwfCommit.Recording.Coverage.TreeCandidates
import OwfCommit.Recording.Coverage.SourceHeavy

/-! Root candidates read the protected source log, the first tree wire,
and the packet at the selected native mask. -/
namespace OwfCommit.MaskCandidates

open NativeTape.Reader NativeHonestTree NativeSenderOpening
open scoped Classical
noncomputable section

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
private abbrev A := ProtocolGrid.schedule K f
variable (i : Fin ((A K f).copies.count n))

/-- The prefix saved at this source boundary stays fixed throughout the
parent jobs and the mask exchange. -/
def sourceWire (t : Transcript) : Transcript :=
  (t.drop (i.val * (A K f).copies.span n)).take (SourceCompletion.sourceRounds K f n normal i)

theorem protected_append (t suffix : Transcript)
    (reached : SourceCompletion.boundary K f n normal i ≤ t.length) :
    sourceWire K f n normal i (t ++ suffix) = sourceWire K f n normal i t := by
  let off := i.val * (A K f).copies.span n
  let count := SourceCompletion.sourceRounds K f n normal i
  change off + count ≤ t.length at reached
  have past : off ≤ t.length := by omega
  have enough : count ≤ (t.drop off).length := by rw [List.length_drop]; omega
  change ((t ++ suffix).drop off).take count = (t.drop off).take count
  rw [List.drop_append,Nat.sub_eq_zero_of_le past,List.drop_zero,List.take_append,
    Nat.sub_eq_zero_of_le enough,List.take_zero,List.append_nil]

def cut (slack : ℕ) : ℕ :=
  ((ProtocolGrid.thresholdAt K f n ((ProtocolGrid.normal_iff K f n).mp normal)
    (((A K f).copies.pair n i).1)).1.val + 1) + slack

def heavyLeaf (slack : ℕ) (_ : ℕ) (_ : HonestOpening.NodeRecord) (y : Message) : Prop :=
  ∃ v : Bits (d n), ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) v = y ∧
    SourceHeavy.heavy (f n) (cut K f n normal i slack) v

def heavyTable {sites indices : ℕ} (slack : ℕ) (t : Transcript) :
    Fin sites → Fin indices → Finset (Bits (d n)) :=
  let shape := SourceCompletion.shape K f n normal i
  SourceHeavy.table (f n) (cut K f n normal i slack) (firstSources shape)
    (TreeCandidates.nodeWire shape (sourceWire K f n normal i t))

variable {T sites padded estimates seeds indices fingerprints : ℕ}
def saved (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (t : Transcript) (raw : RawSource.Raw T padded estimates seeds indices fingerprints) :
    ℕ → Finset Message :=
  LoggedCandidates.fromLog (firstSources (SourceCompletion.shape K f n normal i))
    (heavyTable (sites := sites) K f n normal i slack t) fingerprint raw

theorem saved_append (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : RawSource.Raw T padded estimates seeds indices fingerprints) (t suffix : Transcript)
    (reached : SourceCompletion.boundary K f n normal i ≤ t.length) :
    saved (sites := sites) K f n normal i slack fingerprint (t ++ suffix) raw =
      saved (sites := sites) K f n normal i slack fingerprint t raw := by
  simp only [saved,heavyTable,protected_append K f n normal i t suffix reached]

theorem saved_card (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : RawSource.Raw T padded estimates seeds indices fingerprints) (t : Transcript) (id : ℕ) :
    (saved (sites := sites) K f n normal i slack fingerprint t raw id).card ≤ 1 :=
  LoggedCandidates.card_le_one _ _ _

private abbrev Source := SourceInstrument.Saved T padded estimates seeds indices fingerprints sites

/-- This function has the candidate argument type of the operational pre-root mean. -/
def atMask {C : Circuit} {W : ℕ} (positive : 1 ≤ n) (slack : ℕ)
    (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (p : PostMaskCut.Masked C (OrderedRecorder.Memory F (A K f) n W
      (Source (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
        (indices := indices) (fingerprints := fingerprints) (sites := sites)))) :
    Finset (Bits (F.width n)) :=
  TreeCandidates.masked K f n normal i positive
    (p.transcript.drop (i.val * (A K f).copies.span n)) p.packet
    (saved (sites := sites) K f n normal i slack fingerprint p.transcript
      (RawSource.erase (p.memory.sources i)))

end
end OwfCommit.MaskCandidates
