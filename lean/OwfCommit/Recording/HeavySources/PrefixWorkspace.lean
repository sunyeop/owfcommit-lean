import OwfCommit.Recording.HeavySources.CommonWorkspace
import OwfCommit.Recording.HeavySources.Preparation

/-! A single finite public tree covers all private recorders, including
recorders with different states, outcomes and stop rules. It can index the
common workspace before a selected native source measurement. -/
namespace OwfCommit.HeavyPrefixWorkspace

open NativeSenderOpening ProverInstruments PrefixExecution RecorderInstrument
open PrivateStopping KeyInjection PublicHashKey
open scoped Classical
noncomputable section

abbrev Coordinate (C : Circuit) := Transcript × C.Control

section PublicTree

variable (C : Circuit) (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule)

/-- Follow any finite report of the sender at this public row. The same
receiver tape is kept on the whole path, and invalid exchanges disappear. -/
def successors (tape : Tape A n) (j : ℕ) (p : Coordinate C) : Finset (Coordinate C) :=
  Finset.univ.biUnion fun o : Fin (C.send j p.1 p.2).outcomes =>
    match (C.send j p.1 p.2).report o with
    | none => ∅
    | some (m,c) =>
      let t := p.1 ++ [(m,wire A n R tape p.1 m)]
      if R.valid n t then {(t,c)} else ∅

def fixed (tape : Tape A n) : ℕ → Finset (Coordinate C)
  | 0 => {([],C.control)}
  | j+1 => (fixed tape j).biUnion (successors C A n R tape j)

/-- A recorder-independent finite family of public transcript/control pairs. -/
def tree (j : ℕ) : Finset (Coordinate C) :=
  Finset.univ.biUnion fun tape : Tape A n => fixed C A n R tape j

abbrev Prefix (j : ℕ) := ↥(tree C A n R j)

end PublicTree

section Support

variable {C : Circuit} (D : Recording C)

private theorem supported_before (j : ℕ) (p : Row D) (e : Emission D)
    (seen : some e ∈ (emitBefore D j p).support) :
    ∃ o : Fin (C.send j p.transcript p.control).outcomes,
      (C.send j p.transcript p.control).report o = some (e.digest,e.control) := by
  obtain ⟨step,_,sampled⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases step with _ | ⟨m,mem,state⟩
  · simp at sampled
  · dsimp only at sampled
    rw [Action.run, PMF.map_comp] at sampled
    obtain ⟨o,_,h⟩ := (PMF.mem_support_map_iff _ _ _).mp sampled
    refine ⟨o,?_⟩
    rcases found : (C.send j p.transcript p.control).report o with _ | ⟨packet,c⟩
    · simp [Function.comp_apply,found] at h
    · simp only [Function.comp_apply,found,Option.map_some] at h
      cases Option.some.inj h
      rfl

/-- A pre-send recorder may change the state and a post-send recorder may
abort, but the reported packet and next sender control come from `C.send`. -/
theorem supported_send (j : ℕ) (p : Row D) (e : Emission D) (seen : some e ∈ (emit D j p).support) :
    ∃ o : Fin (C.send j p.transcript p.control).outcomes,
      (C.send j p.transcript p.control).report o = some (e.digest,e.control) := by
  rcases after : D.postSend with _ | op
  · exact supported_before D j p e (by simpa only [emit,after] using seen)
  · rw [emit,after] at seen
    obtain ⟨out,sent,post⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    rcases out with _ | before
    · simp [afterEmission] at post
    · obtain ⟨read,_,h⟩ := (PMF.mem_support_map_iff _ _ _).mp post
      rcases read with _ | ⟨m,mem,state⟩
      · cases h
      · cases Option.some.inj h
        exact supported_before D j p before sent

variable (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule)
  (choose : Predicate D A n) (active : Active A n) (tape : Tape A n)

/-- The actual pruned run uses the fixed-tape public tree regardless of any
past private state changes, records, or first-hit decisions. -/
theorem pruned_fixed_mem (j : ℕ) {p : Row D}
    (seen : some p ∈ ((pruned D A n R choose tape active).run j).support) :
    (p.transcript,p.control) ∈ fixed C A n R tape j := by
  induction j generalizing p with
  | zero =>
    change some p ∈ ((PMF.pure (first D)).map some).support at seen
    rw [PMF.pure_map,PMF.mem_support_pure_iff] at seen
    obtain rfl := Option.some.inj seen
    exact Finset.mem_singleton_self _
  | succ j ih =>
    obtain ⟨old,reached,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    rcases old with _ | old
    · simp [Process.advance] at after
    · change some p ∈ ((emit D j old).map (fun o => keep D (next D A n R choose tape j old o active))).support at after
      obtain ⟨out,sent,kept⟩ := (PMF.mem_support_map_iff _ _ _).mp after
      rcases out with _ | e
      · cases kept
      · obtain ⟨o,report⟩ := supported_send D j old e sent
        let reply := wire A n R tape old.transcript e.digest
        let t := old.transcript ++ [(e.digest,reply)]
        change keep D ((answer D n R old.transcript e reply).map (fun q =>
          (q,gate D A n choose j old.transcript e reply active))) = some p at kept
        have answerEq : answer D n R old.transcript e reply =
          if R.valid n t then some ⟨t,e.control,e.state,e.memory⟩ else none := rfl
        rw [answerEq] at kept
        split at kept
        · rename_i valid
          simp only [Option.map_some,keep] at kept
          split at kept
          · cases Option.some.inj kept
            apply Finset.mem_biUnion.mpr
            refine ⟨(old.transcript,old.control),ih reached,?_⟩
            unfold successors
            apply Finset.mem_biUnion.mpr
            exact ⟨o,Finset.mem_univ _,by simp [report,t,reply,valid]⟩
          · contradiction
        · simp [keep] at kept

theorem pruned_mem (j : ℕ) {p : Row D}
    (seen : some p ∈ ((pruned D A n R choose tape active).run j).support) :
    (p.transcript,p.control) ∈ tree C A n R j :=
  Finset.mem_biUnion.mpr ⟨tape,Finset.mem_univ _,pruned_fixed_mem D A n R choose active tape j seen⟩

omit tape in
/-- Any sampling procedure for the receiver tape stays in the common tree.
This also covers fixing as-yet unread tape coordinates. -/
theorem mixture_mem {X : Type} (μ : PMF X) (toTape : X → Tape A n) (j : ℕ) {p : Row D}
    (seen : some p ∈ (μ.bind fun x => (pruned D A n R choose (toTape x) active).run j).support) :
    (p.transcript,p.control) ∈ tree C A n R j := by
  obtain ⟨x,_,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  exact pruned_mem D A n R choose active (toTape x) j live

end Support

section Native

open NativeCoverage SourceStopExecution
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.HeavyCutLaw.recording from OwfCommit.Recording.HeavySources.CutLaw
open private OwfCommit.ParentCountingLaw.choose from OwfCommit.Binding.SecondPhase.ParentCountingLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d) (C : Circuit) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev R := ExchangeGrammar.rule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)

variable (normal : (A I f).normal n = true)

/-- This index set is independent of the source recorder, root recorder,
and which component is currently enabled. -/
abbrev SourcePrefix (i : Copy I f n) :=
  Prefix C (A I f) n (R I f) (FreshParent.sourceCut I.wire f n normal i)

variable {W T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

variable (ops : Copy I f n → Transcript → C.Control →
    Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (rawInitial : Copy I f n → RawSource.Raw T padded estimates seeds indices fingerprints)
  (rootFactory : Copy I f n → Transcript → Message → C.Control →
    RawSource.Raw T padded estimates seeds indices fingerprints → Plan Ω E (Bits (F.width n)) C.memory)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1200 in
theorem before_mem (c : Comp I f n) (i : Copy I f n)
    (p : Row (OwfCommit.HeavyCapturedCut.recording I f C n normal ops rawInitial rootFactory (W := W) c))
    (seen : some p ∈ (HeavyCapturedCut.before I f C n normal ops rawInitial rootFactory (W := W) c i).support) :
    (p.transcript,p.control) ∈ tree C (A I f) n (R I f) (FreshParent.sourceCut I.wire f n normal i) :=
  mixture_mem (OwfCommit.HeavyCapturedCut.recording I f C n normal ops rawInitial rootFactory (W := W) c) (A I f) n (R I f)
    (OwfCommit.ParentCountingLaw.choose I f C n normal (physicalOps I f C n ops)
      (rawInit I f n rawInitial (sites := sites)) (rawBase I f C n rootFactory (sites := sites)) (W := W) c)
    (componentActive (A I f) n c) (PMF.uniformOfFintype (FreshParent.LeafPast I.wire f n normal i))
    (fun leaf => FreshParent.tape I.wire f n normal i leaf (FreshParent.blankParents I.wire f n normal i))
    (FreshParent.sourceCut I.wire f n normal i) seen

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1200 in
/-- A supported stopped capture has the same two public coordinates as
its own pre-source row. In particular it uses the same padded instrument. -/
theorem source_mem (c : Comp I f n) (i : Copy I f n) (enabled : componentActive (A I f) n c i = true)
    (p : Row (OwfCommit.HeavyCapturedCut.recording I f C n normal ops rawInitial rootFactory (W := W) c))
    (seen : some p ∈ (HeavyCutLaw.sourceLaw I f C n normal ops rawInitial rootFactory (W := W) c i).support) :
    (p.transcript,p.control) ∈ tree C (A I f) n (R I f) (FreshParent.sourceCut I.wire f n normal i) := by
  rw [HeavyCapturedCut.sourceLaw_eq I f C n normal ops rawInitial rootFactory c i enabled] at seen
  obtain ⟨q,prior,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases q with _ | q
  · simp [HeavyCapturedCut.capture] at after
  · obtain ⟨out,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp after
    unfold HeavyCapturedCut.handoff at eq
    cases term : out.terminal with
    | none => simp [term] at eq
    | some t =>
      simp only [term,Option.map_some] at eq
      cases Option.some.inj eq
      exact before_mem I f C n normal ops rawInitial rootFactory c i q prior

variable (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory)

open ClassicalInteraction

/-- The unpadded native continuation at each possible source prefix. -/
def family (i : Copy I f n) (p : SourcePrefix I f C n normal i) :
    Instrument (HeavyFreshTrial.Opened I f n) C.memory :=
  HeavyPreparation.instrument I f C n normal factory positive L negate blank W i p.val.1 p.val.2

/-- A common padded instrument, selected by the same public prefix used
by the native unpadded continuation. -/
def instrument (i : Copy I f n) (p : SourcePrefix I f C n normal i) :
    Instrument (HeavyFreshTrial.Opened I f n) C.memory :=
  HeavyCommonWorkspace.atPrefix (family I f C n normal factory positive L negate blank (W := W) i) p

theorem instrument_law (i : Copy I f n) (p : SourcePrefix I f C n normal i) (s : State C.memory) :
    Quantum.law (instrument I f C n normal factory positive L negate blank (W := W) i p) s =
      Quantum.law (HeavyPreparation.instrument I f C n normal factory positive L negate blank W i p.val.1 p.val.2) s :=
  HeavyCommonWorkspace.atPrefix_law (family I f C n normal factory positive L negate blank (W := W) i) p s

theorem workspace_eq (i : Copy I f n) (p q : SourcePrefix I f C n normal i) :
    InstrumentDilation.workspace (instrument I f C n normal factory positive L negate blank (W := W) i p) =
      InstrumentDilation.workspace (instrument I f C n normal factory positive L negate blank (W := W) i q) := rfl

theorem blank_eq (i : Copy I f n) (p q : SourcePrefix I f C n normal i) :
    InstrumentDilation.blank (instrument I f C n normal factory positive L negate blank (W := W) i p) =
      InstrumentDilation.blank (instrument I f C n normal factory positive L negate blank (W := W) i q) := rfl

/-- The common workspace reproduces the unpadded physical preparation on
any input state. The padding and blank label cost no probability mass. -/
theorem forward_law (i : Copy I f n) (p : SourcePrefix I f C n normal i) (s : State C.memory) :
    let J := instrument I f C n normal factory positive L negate blank (W := W) i p
    (Quantum.basis (Quantum.rotate (TrialDilation.forward J)
      (HeavyBasisLaw.initialized J s))).map (TrialDilation.readLabel J) =
      (Quantum.law (HeavyPreparation.instrument I f C n normal factory positive L negate blank W i p.val.1 p.val.2) s).map some := by
  dsimp only
  rw [HeavyBasisLaw.measure_forward,instrument_law]

private abbrev ignoreRaw (i : Copy I f n) (t : Transcript) (m : Message) (c : C.Control)
    (_ : RawSource.Raw T padded estimates seeds indices fingerprints) := factory i t m c

/-- For the actual guarded source-cut row, the common instrument gives
the continued report law with its original abort probability. -/
theorem report_law (c : Comp I f n) (i : Copy I f n)
    (p : Row (OwfCommit.HeavyCutLaw.recording I f C n normal ops rawInitial
      (ignoreRaw I f C n factory) (W := W) c))
    (reached : (p.transcript,p.control) ∈ tree C (A I f) n (R I f) (FreshParent.sourceCut I.wire f n normal i)) :
    Quantum.law (instrument I f C n normal factory positive L negate blank (W := W) i ⟨_,reached⟩) p.state =
      ((HeavyCutLaw.finish I f C n normal ops rawInitial (ignoreRaw I f C n factory)
        positive L negate c i (some p)).map (HeavyFreshTrial.encode I f n i normal)) :=
  (instrument_law I f C n normal factory positive L negate blank i ⟨_,reached⟩ p.state (W := W)).trans
    (HeavyPreparation.instrument_law I f C n normal factory positive L negate blank W ops rawInitial c i p)

end Native

end
end OwfCommit.HeavyPrefixWorkspace
