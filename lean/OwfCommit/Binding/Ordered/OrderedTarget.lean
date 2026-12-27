import OwfCommit.Binding.Ordered.OrderedCollision
import OwfCommit.Binding.Ordered.OrderedRecorder

/-! Instantiate the ordered native target game with the physical source
and root instruments of the recorder. -/
namespace OwfCommit.OrderedTarget

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument TwoPhaseCommitment
open PrivateStopping OrderedRecorder
open PublicHashKey RecordedRun OrderedArrival BranchExecution KeyInjection
open scoped Classical ENNReal
noncomputable section

variable {F : NativeTargetHash.Family} {C : Circuit} (A : Schedule) (n : ℕ) {W : ℕ} [NeZero W]
  {U Y Ω E L : Type} [Fintype Y] [Fintype Ω] [Fintype E] [Fintype L]
  (clock : SourceClock A n) (active : Active A n)
  (sourceInitial : Fin (A.copies.count n) → U)
  (source : Fin (A.copies.count n) → Transcript → C.Control → Instrument Y C.memory)
  (sourceSave : Fin (A.copies.count n) → Y → U)
  (root : Fin (A.copies.count n) → Transcript → Message → C.Control → U → Plan Ω E L C.memory)
  (decode : L → Option (Bits (F.width n)))

private abbrev D := recording (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode

/-- Sample the sender's original mask, run the stopped root measurement on
that packet, and retain the resulting posterior and private roots. -/
def maskEmission (i : Fin (A.copies.count n)) :
    Option (Row (D (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode)) →
      PMF (Option (Saved (D (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode)))
  | none => PMF.pure none
  | some p =>
    (sourceSend A n clock active source sourceSave (PreKeyExecution.boundary A n i) p.transcript
      (p.control,p.state) p.memory).bind fun
      | none => PMF.pure none
      | some m => (rootOperation (F := F) A n (W := W) root decode i m).map fun out =>
          some ⟨p.transcript,⟨m.packet,m.control,out.2.2,out.1⟩⟩

/-- The abstract ordered cut is precisely the actual mask followed by the
root instrument before the receiver key. -/
theorem emission_at_mask (i : Fin (A.copies.count n)) (enabled : active i = true) :
    emission (D (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode)
        (PreKeyExecution.boundary A n i) =
      maskEmission (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode i := by
  funext p
  cases p with
  | none => rfl
  | some p =>
    simp only [emission,maskEmission]
    rw [emit_at_mask (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode i enabled p,
      PMF.map_bind]
    congr 1
    funext m
    cases m <;> simp [PMF.pure_map,PMF.map_comp,Function.comp_def]

/-- The digest operation leaves the physically recorded slots untouched. -/
theorem digestSlots (i : Fin (A.copies.count n)) :
    DigestSlots (D (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode)
      A n i Memory.lists := by
  intro p e seen
  rw [emit_at_digest (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode i p] at seen
  obtain ⟨out,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  rcases out with _ | ⟨packet,c,s⟩
  · cases read
  · exact congrArg (fun v : Emission (D (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) =>
      v.memory.lists i) (Option.some.inj read).symm

section Native

variable {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)

/-- Read the serialized key and compare the digest against the root list
for the chosen copy. -/
def choose (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript) (digest : Message)
    (memory : Memory F (ProtocolGrid.schedule I.wire f) n W U) : Bool :=
  PreKeyRecorder.choose I f n i t digest memory.lists

private abbrev S := ProtocolGrid.schedule I.wire f

/-- On a legal mask at the selected clock the continuation answers the
same emitted packet with the exact wire serialization of the native key. -/
theorem complete_injected (G : Recording C) (R : PublicStop.Rule) (normal : (S I f).normal n = true)
    (i : Fin ((S I f).copies.count n)) (saved : Saved G)
    (clock : saved.transcript.length = PreKeyExecution.boundary (S I f) n i)
    (legal : R.valid n saved.transcript && R.senderOK n saved.transcript saved.emission.digest &&
      (InteractiveHashing.decodeBits ((S I f).inputPred n+1) saved.emission.digest).isSome)
    (key : Index.Keys F n) (rests : Rest (S I f) n i) :
    complete G (S I f) n R (inject (S I f) n i (send I f n key) rests) (some saved) =
      answer G n R saved.transcript saved.emission (List.ofFn (send I f n key)) := by
  let masked : PostMaskCut.Masked C G.Memory :=
    ⟨saved.transcript,saved.emission.digest,saved.emission.control,saved.emission.state,saved.emission.memory⟩
  have reply := PostMaskCut.reply_injected n R I f normal i masked clock legal key rests
  change answer G n R saved.transcript saved.emission
    ((R.protocol (S I f).copies.protocol).reply n (inject (S I f) n i (send I f n key) rests)
      masked.transcript masked.packet) = _
  rw [reply]

end Native

end
end OwfCommit.OrderedTarget
