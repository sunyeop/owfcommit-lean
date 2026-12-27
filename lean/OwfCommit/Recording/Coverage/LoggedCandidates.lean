import OwfCommit.Extraction.RawSource
import OwfCommit.Trees.SourceCompletion
import OwfCommit.Arguments.Permutations.PermutationDecoder

/-! Read the first positive entry for each source directly from its stopped log. -/
namespace OwfCommit.LoggedCandidates

open SourceStopExecution SourceStopExecution.Recorder NativeTape.Reader
open scoped Classical
noncomputable section

variable {sites padded estimates seeds indices fingerprints T : ℕ} {Image : Type}

/-- The public analysis of a logged outcome uses just the protected heavy
sets and the seed-indexed fingerprint function. -/
def readPositive (heavy : Fin sites → Fin indices → Finset Image)
    (fingerprint : Fin seeds → Image → Fin fingerprints) (site : Fin padded)
    (o : Outcome estimates seeds indices fingerprints) : Option ℕ :=
  match Operations.observed o with
  | some (g, some (z,fp)) =>
    if h : site.val < sites then
      if fp ∈ (heavy ⟨site.val,h⟩ z).image (fingerprint g) then some z.val else none
    else none
  | _ => none

private def reader (heavy : Fin sites → Fin indices → Finset Image)
    (fingerprint : Fin seeds → Image → Fin fingerprints) :
    Kernel Unit (Outcome estimates seeds indices fingerprints) padded where
  draw := fun _ _ => PMF.pure none
  advance := fun _ _ _ => ()
  positive := readPositive heavy fingerprint

def first (heavy : Fin sites → Fin indices → Finset Image)
    (fingerprint : Fin seeds → Image → Fin fingerprints)
    (raw : RawSource.Raw T padded estimates seeds indices fingerprints) (site : Fin sites) :
    Option ℕ :=
  (reader heavy fingerprint).savedLog raw.records site

theorem first_eq_capture {d : ℕ} [Nonempty (Fin seeds)]
    (R : Operations sites padded d estimates seeds indices fingerprints Image)
    (raw : RawSource.Raw T padded estimates seeds indices fingerprints) (site : Fin sites) :
    first R.heavy R.fingerprint raw site = SourceCapture.firstCandidate R raw.records site :=
  (reader R.heavy R.fingerprint).savedLog_congr R.kernel rfl _ _

/-- An index too large for the actual node never aliases a shorter word. -/
def decode (width z : ℕ) : Option Message :=
  if h : z < 2^width then some (List.ofFn ((PermutationDecoder.binary width).symm ⟨z,h⟩)) else none

@[simp] theorem decode_encode {width : ℕ} (w : Bits width) :
    decode width ((PermutationDecoder.binary width) w).val = some (List.ofFn w) := by
  simp [decode, ((PermutationDecoder.binary width) w).isLt]

/-- A job ID identifies its chronological source slot. Its saved index is
decoded at that job's output width. -/
def word? (jobs : Jobs) (saved : Fin sites → Option ℕ) (id : ℕ) : Option Message := do
  let (job,k) ← jobs.zipIdx.find? (fun entry => entry.1.1 == id)
  if h : k < sites then
    let z ← saved ⟨k,h⟩
    decode job.2.outputWidth z
  else none

def leafWords (jobs : Jobs) (saved : Fin sites → Option ℕ) (id : ℕ) : Finset Message :=
  (word? jobs saved id).toFinset

@[simp] theorem mem_leafWords (jobs : Jobs) (saved : Fin sites → Option ℕ) (id : ℕ) (w : Message) :
    w ∈ leafWords jobs saved id ↔ word? jobs saved id = some w := by
  cases h : word? jobs saved id <;> simp [leafWords,h,eq_comm]

theorem card_le_one (jobs : Jobs) (saved : Fin sites → Option ℕ) (id : ℕ) :
    (leafWords jobs saved id).card ≤ 1 := by
  cases h : word? jobs saved id <;> simp [leafWords,h]

/-- Distinct public IDs make the recorder's chronological slot lookup
the inverse of labeling a source by its job ID. -/
theorem find_at {jobs : Jobs} (distinct : (jobs.map Prod.fst).Nodup) {k id : ℕ}
    {N : NativeHonestTree.NodeSpec} (atSlot : jobs[k]? = some (id,N)) :
    jobs.zipIdx.find? (fun entry => entry.1.1 == id) = some ((id,N),k) := by
  obtain ⟨hk,atK⟩ := List.getElem?_eq_some_iff.mp atSlot
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨by simp,k,by simpa using hk,by simp [List.getElem_zipIdx,atK],?_⟩
  intro j hj
  have hj' : j < jobs.length := hj.trans hk
  have different : jobs[j].1 ≠ id := by
    intro eq
    have equal : (jobs.map Prod.fst)[j]'(by simpa using hj') =
        (jobs.map Prod.fst)[k]'(by simpa using hk) := by simpa [atK] using eq
    have := distinct.getElem_inj.mp equal
    omega
  simp [List.getElem_zipIdx,different]

theorem leafWords_at {jobs : Jobs} (distinct : (jobs.map Prod.fst).Nodup) {id : ℕ}
    {N : NativeHonestTree.NodeSpec} {c : Fin sites} (atSlot : jobs[c.val]? = some (id,N))
    (saved : Fin sites → Option ℕ) {z : ℕ} {w : Message} (read : saved c = some z)
    (dec : decode N.outputWidth z = some w) : w ∈ leafWords jobs saved id := by
  rw [mem_leafWords]
  simp [word?,find_at distinct atSlot,c.isLt,read,dec]

def fromLog (jobs : Jobs) (heavy : Fin sites → Fin indices → Finset Image)
    (fingerprint : Fin seeds → Image → Fin fingerprints)
    (raw : RawSource.Raw T padded estimates seeds indices fingerprints) :
    ℕ → Finset Message :=
  leafWords jobs (first heavy fingerprint raw)

theorem fromLog_eq_capture {d : ℕ} [Nonempty (Fin seeds)]
    (jobs : Jobs) (R : Operations sites padded d estimates seeds indices fingerprints Image)
    (raw : RawSource.Raw T padded estimates seeds indices fingerprints) :
    fromLog jobs R.heavy R.fingerprint raw =
      leafWords jobs (SourceCapture.firstCandidate R raw.records) := by
  unfold fromLog
  rw [show first R.heavy R.fingerprint raw = SourceCapture.firstCandidate R raw.records from
    funext (first_eq_capture R raw)]

end
end OwfCommit.LoggedCandidates
