import OwfCommit.Binding.SecondPhase.ParentCountingLaw
import OwfCommit.Commitment.MaskCandidates

/-! On every live branch, the source list observed at the mask equals the
list fixed before the first parent challenge. -/
namespace OwfCommit.SavedAtMask

open PrivateStopping NativeSenderOpening ProverInstruments PrefixExecution
open NativeTape.Reader ParentCountingLaw
open scoped Classical
noncomputable section

private theorem step_prefix {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n j : ℕ)
    (w : Message) {start : Option (Row D)} {q : Row D}
    (seen : some q ∈ (step D R n j w start).support) :
    ∃ p, start = some p ∧ p.transcript <+: q.transcript ∧ p.memory = q.memory := by
  cases start with
  | none => simp [step] at seen
  | some p =>
    obtain ⟨out,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases out with _ | ⟨m,c,s⟩
    · cases same
    · let reply := if R.valid n p.transcript && R.senderOK n p.transcript m then w else []
      let next := p.transcript ++ [(m,reply)]
      change (if R.valid n next then some (⟨next,c,s,p.memory⟩ : Row D) else none) = some q at same
      split at same
      · cases Option.some.inj same
        exact ⟨p,rfl,⟨_,rfl⟩,rfl⟩
      · cases same

private theorem drive_prefix {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n j : ℕ)
    (ws : List Message) {start : Option (Row D)} {q : Row D}
    (seen : some q ∈ (drive D R n j ws start).support) :
    ∃ p, start = some p ∧ p.transcript <+: q.transcript ∧ p.memory = q.memory := by
  induction ws generalizing j start with
  | nil =>
    have eq : some q = start := by simpa [drive] using seen
    exact ⟨q,eq.symm,List.prefix_refl _,rfl⟩
  | cons w ws ih =>
    obtain ⟨mid,hmid,hq⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    obtain ⟨r,rfl,tail,memory⟩ := ih _ hq
    obtain ⟨p,hp,head,pm⟩ := step_prefix D R n j w hmid
    exact ⟨p,hp,head.trans tail,pm.trans memory⟩

theorem parents_preserve {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n j : ℕ)
    (jobs : Jobs) {start : Option (Row D)} {q : Row D}
    (seen : some q ∈ (freshJobs D R n jobs j start).support) :
    ∃ p, start = some p ∧ p.transcript <+: q.transcript ∧ p.memory = q.memory := by
  rw [← freshJobs_eq] at seen
  obtain ⟨ws,_,run⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  exact drive_prefix D R n j ws run

private abbrev A {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) := ProtocolGrid.schedule K f

section Guarded

open PublicHashKey RecorderInstrument
open FreshParent (sourceRows sourceCut blankParents blankLeaves LeafPast Parents)
open ParentJobCoins (jobs)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I.wire f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev SourceContext (T padded estimates seeds indices fingerprints sites : ℕ) :=
  SourceInstrument.Saved T padded estimates seeds indices fingerprints sites

variable (ops : Fin ((A I.wire f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (initial : Fin ((A I.wire f).copies.count n) → SourceContext T padded estimates seeds indices fingerprints sites)
  (root : Fin ((A I.wire f).copies.count n) → Transcript → Message → C.Control →
    SourceContext T padded estimates seeds indices fingerprints sites → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Fin ((A I.wire f).componentsPred n+1))
  (i : Fin ((A I.wire f).copies.count n))

private abbrev guarded : Recording C :=
  GuardedTransfer.recorder I f C n normal ops initial root some (W := W) component

local notation "D₀" => (guarded I f C n normal ops initial root component (W := W))
local notation "R₀" => (ExchangeGrammar.rule I.wire f)
local notation "active₀" => (componentActive (A I.wire f) n component)

private abbrev choose : Predicate (guarded I f C n normal ops initial root component (W := W)) (A I.wire f) n :=
  fun copy t m mem => PreKeyRecorder.choose I f n copy t m mem.lists

local notation "choose₀" => (choose I f C n normal ops initial root component (W := W))



theorem saved_at_source (slack : ℕ) (fp : Fin seeds → Bits (d n) → Fin fingerprints)
    {mask : PostMaskCut.Masked C (D₀).Memory}
    (live : some mask ∈ (RootCoverage.preRootLaw I f C n normal ops initial root component i (W := W)).support) :
    ∃ leaf p, some p ∈ (sourceRows I.wire f D₀ R₀ n normal i choose₀ active₀
      (FreshParent.tape I.wire f n normal i leaf (blankParents I.wire f n normal i))).support ∧
      p.transcript <+: mask.transcript ∧ p.memory = mask.memory ∧
      MaskCandidates.saved (sites := sites) I.wire f n normal i slack fp mask.transcript
          (RawSource.erase (mask.memory.sources i)) =
        MaskCandidates.saved (sites := sites) I.wire f n normal i slack fp p.transcript
          (RawSource.erase (p.memory.sources i)) := by
  rw [guarded_job_law] at live
  obtain ⟨leaf,_,afterLeaf⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨start,atSource,later⟩ := (PMF.mem_support_bind_iff _ _ _).mp afterLeaf
  obtain ⟨last,afterParents,atMask⟩ := (PMF.mem_support_bind_iff _ _ _).mp later
  cases last with
  | none => simp [RootCoverage.sendAtMask] at atMask
  | some last =>
    obtain ⟨out,_,found⟩ := (PMF.mem_support_map_iff _ _ _).mp atMask
    rcases out with _ | ⟨packet,ctrl,state⟩
    · cases found
    · cases Option.some.inj found
      obtain ⟨p,rfl,earlier,mem⟩ := parents_preserve D₀ R₀ n _ _ afterParents
      refine ⟨leaf,p,atSource,earlier,mem,?_⟩
      have clk := FreshParent.sourceRows_clock I.wire f D₀ R₀ n normal i choose₀ active₀ _ atSource
      obtain ⟨suffix,extension⟩ := earlier
      dsimp only
      rw [← extension,← mem]
      exact MaskCandidates.saved_append (sites := sites) I.wire f n normal i slack fp _ _ _ clk.ge

end Guarded
end
end OwfCommit.SavedAtMask
