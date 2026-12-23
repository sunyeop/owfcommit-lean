import V19HeavyWorkspaceReflection
import V19HeavyWorkspaceContinuation

/-! The physical opposite-sector read on the enlarged sender marginalizes
to the native read, with the retained workspace kept through both projections
and the reflection. -/
namespace OwfCommit.V19HeavyReflectedMarginal

open ClassicalInteraction Matrix CompilerTarget NativeSenderOpening ProverInstruments TwoPhaseCommitment V19HeavyWorkspaceSender
open V19HeavyWorkspaceReflection V19InstrumentReflection V19SecondReadout V19PublicKey
open scoped Classical ENNReal
noncomputable section

set_option backward.isDefEq.respectTransparency false

private def project {d w : ℕ} (A : Layout d w) (x : Fin A.dim) : Fin d :=
  (A.coordinates x).1

private theorem diagonal_extend {d w : ℕ} (A : Layout d w) (g : Fin d → ℂ) :
    Matrix.diagonal (g ∘ project A) = A.extend A (Matrix.diagonal g) := by
  ext x y : 1
  obtain ⟨⟨a,s⟩,rfl⟩ := A.coordinates.symm.surjective x
  obtain ⟨⟨b,t⟩,rfl⟩ := A.coordinates.symm.surjective y
  rw [Layout.extend_entry]
  by_cases hab : a = b <;> by_cases hst : s = t <;>
    simp [project,hab,hst,Prod.mk.injEq]

private theorem phase_reduce {d w : ℕ} (A : Layout d w) (labels : List (Fin d → Bool))
    (j : ℕ) (ρ : Operator A.dim) :
    A.reduce (OpeningHybrid.phaseBefore (labels.map (fun b => b ∘ project A)) j ρ) =
      OpeningHybrid.phaseBefore labels j (A.reduce ρ) := by
  induction labels generalizing j ρ with
  | nil => rfl
  | cons b labels ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.map_cons,OpeningHybrid.phaseBefore,ih]
      congr 1
      rw [XorHybrid.phaseFlip_eq_conjugation,XorHybrid.phaseFlip_eq_conjugation]
      change A.reduce (Matrix.diagonal ((fun a => if b a then (-1 : ℂ) else 1) ∘ project A) * ρ *
        (Matrix.diagonal ((fun a => if b a then (-1 : ℂ) else 1) ∘ project A))ᴴ) = _
      rw [diagonal_extend,Layout.reduce_conjugate]
      rfl

private theorem system_expanded {d w : ℕ} (A : Layout d w) {u : ℕ} (x : Fin (A.dim*u)) :
    project A ((finProdFinEquiv : Fin A.dim × Fin u ≃ _).symm x).1 =
      ((finProdFinEquiv : Fin d × Fin u ≃ _).symm (project (expanded A u) x)).1 := by
  let q := (finProdFinEquiv : Fin A.dim × Fin u ≃ _).symm x
  change (A.coordinates q.1).1 =
    ((finProdFinEquiv : Fin d × Fin u ≃ _).symm (finProdFinEquiv ((A.coordinates q.1).1,q.2))).1
  rw [Equiv.symm_apply_apply]

private theorem finite_marginal {d w : ℕ} (A : Layout d w)
    (μ : PMF (Option (Bool × Fin A.dim))) (ν : PMF (Option (Bool × Fin d)))
    (none_eq : μ none = ν none)
    (some_eq : ∀ b a, (∑ s, μ (some (b,A.coordinates.symm (a,s)))) = ν (some (b,a))) :
    μ.map (Option.map fun (b,x) => (b,project A x)) = ν := by
  ext v
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_option]
  cases v with
  | none => simpa using none_eq
  | some v =>
    obtain ⟨b,a⟩ := v
    rw [Fintype.sum_prod_type]
    simp only [Option.map_none,reduceCtorEq,ite_false,zero_add,Option.map_some,Option.some.injEq,Prod.mk.injEq]
    apply (Eq.trans _ (some_eq b a))
    rw [Fintype.sum_eq_single b]
    · rw [← A.coordinates.symm.sum_comp]
      rw [Fintype.sum_prod_type]
      simp only [project,Equiv.apply_symm_apply,true_and]
      rw [Fintype.sum_eq_single a]
      · simp
      · intro x ne
        simp [Ne.symm ne]
    · intro x ne
      simp [Ne.symm ne]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w)
  (blank : Fin w) (R : PublicStop.Rule) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
local notation "C₊" => circuit C memory opening blank
local notation "drop" => forget C memory opening blank (P I f R) n
variable (i : Fin ((A I f).copies.count n)) (L : Implementation C) (negate : Bool) (positive : 1 ≤ n)

private abbrev Test (p : Position C (P I f R) n) := localTest C _ n p
private abbrev LargeTest (p : Position C₊ (P I f R) n) := localTest C₊ _ n p

private def rowReduced (p : Position C₊ (P I f R) n)
    (row : Row (A I f) R n i (LargeTest I f C memory opening blank R n p)) :
    Row (A I f) R n i (Test I f C R n (drop p)) :=
  ⟨row.transcript,fun j => row.transcript_eq (opening.coordinates.symm (j,blank)),row.normal,row.head,row.header,row.second⟩

private theorem parse_reduced (p : Position C₊ (P I f R) n) :
    (V19SecondReadout.parse (A I f) R C₊ n i p).map (rowReduced I f C memory opening blank R n i p) =
      V19SecondReadout.parse (A I f) R C n i (drop p) := by
  simp only [V19SecondReadout.parse,forget]
  split
  · split <;> split <;> try simp_all [rowReduced]
    all_goals split <;> simp_all
    rename_i a ha second b hb
    have same := Option.some.inj (ha.symm.trans hb)
    exact ⟨same ▸ second,same⟩
  · rfl

private theorem labels_reduced (p : Position C₊ (P I f R) n) :
    (A I f).copies.honestOpening.shareLabels (LargeTest I f C memory opening blank R n p) n =
    ((A I f).copies.honestOpening.shareLabels (Test I f C R n (drop p)) n).map
      (fun b => b ∘ project opening) := by
  let H := (A I f).copies.honestOpening
  let label (j : Fin (if H.normal n then H.componentsPred n+1 else 1)) (a : Fin C.output) :=
    ((H.decode n p.transcript (C.witness p.transcript p.control a)).map (fun data => data.shareVector j)).getD false
  change List.ofFn (fun j => label j ∘ project opening) = (List.ofFn label).map _
  rw [List.map_ofFn]
  rfl

private theorem pick_reduced (p : Position C₊ (P I f R) n)
    (row : Row (A I f) R n i (LargeTest I f C memory opening blank R n p))
    (b : Bool) (x : Fin opening.dim) :
    row.pick b x = (rowReduced I f C memory opening blank R n i p row).pick b (project opening x) := by
  have shares : row.share x = (rowReduced I f C memory opening blank R n i p row).share (project opening x) := by
    change ((A I f).copies.honestOpening.shareLabels (LargeTest I f C memory opening blank R n p) n).get _ x =
      ((A I f).copies.honestOpening.shareLabels (Test I f C R n (drop p)) n).get _ (project opening x)
    simp only [HonestOpeningRealization.shareLabels,List.get_ofFn]
    rfl
  simp only [Row.pick, shares]
  rfl

private theorem selected_reduced (p : Position C₊ (P I f R) n)
    (row : Row (A I f) R n i (LargeTest I f C memory opening blank R n p)) :
    opening.reduce (row.selected false) =
      (rowReduced I f C memory opening blank R n i p row).selected false := by
  let k := (A I f).copies.pair n i |>.1.val
  let challenge := (LargeTest I f C memory opening blank R n p).challengeState (P I f R) n false
  let lbs : List (Fin C.output → Bool) := (A I f).copies.honestOpening.shareLabels (Test I f C R n (drop p)) n
  have eq := congrArg (fun bs : List (Fin opening.dim → Bool) =>
    opening.reduce (OpeningHybrid.phaseBefore bs k challenge)) (labels_reduced I f C memory opening blank R n p)
  refine eq.trans ((phase_reduce opening lbs k challenge).trans ?_)
  exact congrArg (OpeningHybrid.phaseBefore lbs k) (local_challenge C memory opening blank (P I f R) n p false)


private abbrev J (p : Position C₊ (P I f R) n) := C.distinguish p.transcript p.control
private abbrev space (p : Position C₊ (P I f R) n) := InstrumentDilation.workspace (J I f C memory opening blank R n p)
private abbrev big (p : Position C₊ (P I f R) n) := expanded opening (space I f C memory opening blank R n p)
private abbrev smallGate (p : Position C₊ (P I f R) n) :=
  gates (J I f C memory opening blank R n p) (L.implement p.transcript p.control) (!negate)
private abbrev largeGate (p : Position C₊ (P I f R) n) :=
  gates (C₊.distinguish p.transcript p.control)
    ((implementation C memory opening blank L).implement p.transcript p.control) (!negate)

section Rows
local notation "lay[" p "]" => big I f C memory opening blank R n p
local notation "gate[" p "]" => smallGate I f C memory opening blank R n L negate p
local notation "lift[" p "]" => largeGate I f C memory opening blank R n L negate p
local notation "red[" p "," row "]" => rowReduced I f C memory opening blank R n i p row

private theorem sector_layout  (p : Position C₊ (P I f R) n)
    (row : Row (A I f) R n i (LargeTest I f C memory opening blank R n p)) (b : Bool) :
    row.sector lift[p] b = (lay[p]).extend lay[p] ((red[p,row]).sector gate[p] b) := by
  unfold Row.sector EdgeDephasing.selectionProjector
  rw [← diagonal_extend]
  congr 1
  funext x
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,
    pick_reduced I f C memory opening blank R n i p row]
  exact congrArg (fun a => if (red[p,row]).pick b a then (1 : ℂ) else 0)
    (system_expanded opening x)

private theorem transition_layout  (p : Position C₊ (P I f R) n)
    (row : Row (A I f) R n i (LargeTest I f C memory opening blank R n p)) (b : Bool) :
    row.transitionGate lift[p] b = (lay[p]).extend lay[p] ((red[p,row]).transitionGate gate[p] b) := by
  have liftedReflection : (lay[p]).extend lay[p] (V19PhysicalReadout.reflect gate[p]) = V19PhysicalReadout.reflect lift[p] :=
    reflect_layout opening (J I f C memory opening blank R n p) (L.implement p.transcript p.control) (!negate)
  unfold Row.transitionGate Row.reflection
  rw [sector_layout I f C memory opening blank R n i L negate p row,
    sector_layout I f C memory opening blank R n i L negate p row,
    ← liftedReflection,← Layout.extend_mul,← Layout.extend_mul]

private theorem output_reduced  (p : Position C₊ (P I f R) n)
    (row : Row (A I f) R n i (LargeTest I f C memory opening blank R n p)) (b : Bool) :
    (lay[p]).reduce (row.output lift[p] b) = (red[p,row]).output gate[p] b := by
  have init : (lift[p]).init = opening.extend lay[p] (gate[p]).init :=
    (initialized_layout opening (InstrumentDilation.blank (J I f C memory opening blank R n p))).symm
  rw [Row.output,transition_layout I f C memory opening blank R n i L negate p row,
    Layout.reduce_conjugate,Row.prepared, V19PhysicalReadout.Dilation.prepare,init,
    Layout.reduce_conjugate,selected_reduced I f C memory opening blank R n i p row]
  rfl

private theorem response_reduced (p : Position C₊ (P I f R) n)
    (row : Row (A I f) R n i (LargeTest I f C memory opening blank R n p)) :
    (row.response lift[p]).map (Option.map fun (b,x) => (b,project lay[p] x)) = (red[p,row]).response gate[p] := by
  apply finite_marginal lay[p]
  · have trace (b : Bool) := congrArg (fun ρ : Operator _ => ρ.trace.re)
      (output_reduced I f C memory opening blank R n i L negate p row b)
    simp only [Layout.reduce_trace] at trace
    change ENNReal.ofReal (1 - row.transitionMass lift[p]) =
      ENNReal.ofReal (1 - (red[p,row]).transitionMass gate[p])
    simp only [Row.transitionMass,trace]
  · intro b a
    change (∑ s, ENNReal.ofReal (row.coordinateMass lift[p] b ((lay[p]).coordinates.symm (a,s)))) =
      ENNReal.ofReal ((red[p,row]).coordinateMass gate[p] b a)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => row.coordinate_nonneg lift[p] b ((lay[p]).coordinates.symm (a,s)))]
    congr 1
    have entry := congrArg (fun ρ : Operator _ => (ρ a a).re)
      (output_reduced I f C memory opening blank R n i L negate p row b)
    exact (by simpa only [Layout.reduce,Complex.re_sum,Row.coordinateMass] using entry)

end Rows

def forgetReport : V19SampledWitness.Report C₊ (F.width n) → V19SampledWitness.Report C (F.width n)
  | ⟨t,c,b,a,x⟩ => ⟨t,c,b,project opening a,x⟩

open private OwfCommit.V19SampledWitness.tag from V19SampledWitness

/-- The physical enlarged read retains the same joint law of the transcript,
control, earlier measured share, native witness coordinate, and word. -/
theorem sampleTerminal (p' : Option (Position C₊ (P I f R) n)) :
    (V19SampledWitness.sampleTerminal I f C₊ R n i (implementation C memory opening blank L)
      negate positive p').map (Option.map (forgetReport (F := F) C memory opening blank n)) =
      V19SampledWitness.sampleTerminal I f C R n i L negate positive (p'.map drop) := by
  cases p' with
  | none => simp [V19SampledWitness.sampleTerminal,PMF.pure_map]
  | some p =>
    have parsed := parse_reduced I f C memory opening blank R n i p
    cases h : V19SecondReadout.parse (A I f) R C₊ n i p with
    | none => simp [V19SampledWitness.sampleTerminal,h,← parsed,PMF.pure_map]
    | some row =>
      let B := big I f C memory opening blank R n p
      let G := smallGate I f C memory opening blank R n L negate p
      let Gup := largeGate I f C memory opening blank R n L negate p
      let baseRow := rowReduced I f C memory opening blank R n i p row
      rw [h,Option.map_some] at parsed
      simp only [V19SampledWitness.sampleTerminal,Option.map_some,h,← parsed]
      have response := response_reduced I f C memory opening blank R n i L negate p row
      change (row.response Gup).map _ = baseRow.response G at response
      change ((row.response Gup).map _).map _ = (baseRow.response G).map _
      rw [← response, PMF.map_comp,PMF.map_comp]
      congr 1
      funext z
      rcases z with _ | ⟨b,x⟩
      · rfl
      · change (Option.map (forgetReport (F := F) C memory opening blank n))
          ((V19UnlistedOpening.publicWord row positive).map fun w =>
            ⟨p.transcript,p.control,b,Row.system (test := LargeTest I f C memory opening blank R n p) Gup x,w⟩) =
            (V19UnlistedOpening.publicWord baseRow positive).map fun w =>
              ⟨p.transcript,p.control,b,Row.system (test := Test I f C R n (drop p)) G (project B x),w⟩
        have word : V19UnlistedOpening.publicWord row positive = V19UnlistedOpening.publicWord baseRow positive := rfl
        rw [word,Option.map_map]
        congr 1
        funext word
        have coord : project opening (Row.system (test := LargeTest I f C memory opening blank R n p) Gup x) =
            Row.system (test := Test I f C R n (drop p)) G (project B x) := system_expanded opening x
        dsimp [Function.comp_def,forgetReport]
        rw [coord]

/-- In particular, the native reflected word and rejection are unchanged. -/
theorem reflectedWords (p' : Option (Position C₊ (P I f R) n)) :
    V19ForcedCertificate.reflectedWords I f C₊ R n i (implementation C memory opening blank L)
      negate positive p' =
    V19ForcedCertificate.reflectedWords I f C R n i L negate positive (p'.map drop) := by
  rw [← V19SampledWitness.terminal_word,← V19SampledWitness.terminal_word,
    ← sampleTerminal I f C memory opening blank R n i L negate positive p',PMF.map_comp]
  congr 1
  funext x
  cases x <;> rfl


section Continuation

open SourceStopExecution PrefixExecution V19KeyInjection V19TrialDilation V19NativeTrial V19ResampledTrial
open private OwfCommit.V19HeavyWorkspaceSender.step_map from V19HeavyWorkspaceSender
open private OwfCommit.V19HeavyPostMask.route_law from V19HeavyPostMask
open private OwfCommit.V19HeavyPostMask.tailStart from V19HeavyPostMask
open private OwfCommit.V19HeavyPostMask.tailLen from V19HeavyPostMask

private theorem advance_reduce (j : ℕ) (p : Option (Position C₊ (P I f R) n)) :
    (((process C₊ (P I f R) n (R.valid n)).advance j p).map (Option.map drop)) =
      (process C (P I f R) n (R.valid n)).advance j (p.map drop) := by
  cases p with
  | none => simp [Process.advance,PMF.pure_map]
  | some x => exact OwfCommit.V19HeavyWorkspaceSender.step_map C memory opening blank (P I f R) n (R.valid n) j x

private theorem suffix_reduce (j len : ℕ) (p : Option (Position C₊ (P I f R) n)) :
    (V19FirstHitContinuation.suffix (A I f) n R j p len).map (Option.map drop) =
      V19FirstHitContinuation.suffix (A I f) n R j (p.map drop) len := by
  induction len with
  | zero => simp [V19FirstHitContinuation.suffix,PMF.pure_map]
  | succ len ih =>
    rw [V19FirstHitContinuation.suffix,V19FirstHitContinuation.suffix,PMF.map_bind,← ih,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext x
    exact advance_reduce I f C memory opening blank R n (j+len) x

variable {C} in
private def postPositions (tape : Tape (A I f) n) (t : Transcript) (mask : Message)
    (ctrl : C.Control) (ρ : State C.memory) : PMF (Option (Position C (P I f R) n)) :=
  let preDigest := (V19TrialDilation.destination (C := C) (P := P I f R) (n := n) (R.valid n)
    tape t (some (mask,ctrl))).map (fun (u,c) => ⟨tape,u,c,ρ⟩)
  let j := V19BranchExecution.answerAt (A I f) n i
  ((process C (P I f R) n (R.valid n)).advance j preDigest).bind fun p =>
    V19FirstHitContinuation.suffix (A I f) n R (j+1) p ((P I f R).rounds n - (j+1))

variable {C} in
private theorem postMask_law {X : Type} [Fintype X] (abort : X)
    (terminal : V19TrialDilation.Terminal (C := C) (P := P I f R) (n := n) (X := X))
    (tape : Tape (A I f) n) (t : Transcript) (mask : Message) (ctrl : C.Control) (ρ : State C.memory) :
    Quantum.law (V19HeavyPostMask.instrument I f R n i abort terminal tape t mask ctrl) ρ =
      (postPositions I f R n i tape t mask ctrl ρ).bind ((V19HeavyPostMask.bornRead terminal).run abort) := by
  let B := V19HeavyPostMask.bornRead terminal
  have agrees : Matches terminal B := fun _ _ _ _ => rfl
  have compiled := before_matches (beforeSuffix_matches agrees abort (R.valid n)
    (OwfCommit.V19HeavyPostMask.tailStart I f n i) (OwfCommit.V19HeavyPostMask.tailLen I f R n i))
    abort (R.valid n) (V19BranchExecution.answerAt (A I f) n i)
  erw [V19HeavyPostMask.instrument,OwfCommit.V19HeavyPostMask.route_law abort compiled]
  rw [BornRead.before_run,postPositions,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext p
  exact beforeSuffix_run (A I f) R n abort _ _ B p

private theorem postPositions_reduce (tape : Tape (A I f) n) (t : Transcript) (mask : Message)
    (ctrl : C.Control) (ρ : State memory.dim) :
    (postPositions (C := C₊) I f R n i tape t mask ctrl ρ).map (Option.map drop) =
      postPositions (C := C) I f R n i tape t mask ctrl (memory.reducedState ρ) := by
  let dest := V19TrialDilation.destination (C := C) (P := P I f R) (n := n) (R.valid n)
    tape t (some (mask,ctrl))
  let large := dest.map fun (u,c) => (⟨tape,u,c,ρ⟩ : Position C₊ (P I f R) n)
  let small := dest.map fun (u,c) => (⟨tape,u,c,memory.reducedState ρ⟩ : Position C (P I f R) n)
  have eq : large.map drop = small := by
    unfold large small
    cases dest with
    | none => rfl
    | some data => cases data; rfl
  unfold postPositions
  dsimp only
  let j := V19BranchExecution.answerAt (A I f) n i
  have law := advance_reduce I f C memory opening blank R n j large
  rw [eq] at law
  change (PMF.bind ((process C₊ (P I f R) n (R.valid n)).advance j large) _).map (Option.map drop) =
    PMF.bind ((process C (P I f R) n (R.valid n)).advance j small) _
  rw [PMF.map_bind,← law,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext p
  exact suffix_reduce I f C memory opening blank R n _ _ p

open V19HeavySourceContinuation

variable (normal : (A I f).normal n = true)

private theorem encode_report (q : Option (V19SampledWitness.Report C₊ (F.width n))) :
    V19HeavyFreshTrial.encode I f n i normal q =
      V19HeavyFreshTrial.encode I f n i normal (q.map (forgetReport (F := F) C memory opening blank n)) := by
  cases q <;> rfl

private theorem opened_reduce (p : Option (Position C₊ (P I f R) n)) :
    (V19SampledWitness.sampleTerminal I f C₊ R n i (implementation C memory opening blank L)
      negate positive p).map (V19HeavyFreshTrial.encode I f n i normal) =
    (V19SampledWitness.sampleTerminal I f C R n i L negate positive (p.map drop)).map
      (V19HeavyFreshTrial.encode I f n i normal) := by
  rw [← sampleTerminal I f C memory opening blank R n i L negate positive p,PMF.map_comp]
  apply congrArg (fun h => PMF.map h _)
  exact funext (encode_report I f C memory opening blank n i normal)

private theorem fixedOpened_reduce (dataBlank : Fin C.memory) (retainedBlank : Fin memory.dim)
    (tape : Tape (A I f) n) (t : Transcript) (mask : Message) (ctrl : C.Control) (ρ : State memory.dim) :
    Quantum.law (V19HeavyPostMask.instrument I f R n i (none : V19HeavyFreshTrial.Opened I f n)
      (V19HeavyFreshTrial.terminal I f C₊ R n i normal (implementation C memory opening blank L)
        negate positive retainedBlank) tape t mask ctrl) ρ =
    Quantum.law (V19HeavyPostMask.instrument I f R n i (none : V19HeavyFreshTrial.Opened I f n)
      (V19HeavyFreshTrial.terminal I f C R n i normal L negate positive dataBlank)
      tape t mask ctrl) (memory.reducedState ρ) := by
  rw [postMask_law,postMask_law,← postPositions_reduce I f C memory opening blank R n i tape t mask ctrl ρ,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext p
  refine Eq.trans ?_ ((opened_reduce I f C memory opening blank R n i L negate positive normal p).trans ?_)
  · cases p with
    | none => simp [BornRead.run,V19SampledWitness.sampleTerminal,V19HeavyFreshTrial.encode,PMF.pure_map]
    | some p =>
      exact V19HeavyFreshTrial.terminal_law I f C₊ R n i normal
        (implementation C memory opening blank L) negate positive retainedBlank p
  · cases p with
    | none => simp [BornRead.run,V19SampledWitness.sampleTerminal,V19HeavyFreshTrial.encode,PMF.pure_map]
    | some p => exact (V19HeavyFreshTrial.terminal_law I f C R n i normal L negate positive dataBlank (drop p)).symm

/-- Run the actual recompiled enlarged post-mask trial, including native key,
second and later coins, sender messages, reflection, and abort. Every source
coordinate jointly has its original law after tracing the workspace. -/
theorem freshOpened (dataBlank : Fin C.memory) (retainedBlank : Fin memory.dim)
    (t : Transcript) (mask : Message) (ctrl : C.Control) (ρ : State memory.dim) :
    Quantum.law (V19HeavyFreshTrial.fresh I f C₊ R n i normal (implementation C memory opening blank L)
      negate positive retainedBlank t mask ctrl) ρ =
    Quantum.law (V19HeavyFreshTrial.fresh I f C R n i normal L negate positive dataBlank t mask ctrl)
      (memory.reducedState ρ) := by
  let _ : Fintype (Index.Keys F n) := I.finiteKeys n
  simp only [V19HeavyFreshTrial.fresh,V19PrivateRootTrial.law_mix]
  apply congrArg (PMF.bind _)
  funext key
  apply congrArg (PMF.bind _)
  funext second
  apply congrArg (PMF.bind _)
  funext later
  exact fixedOpened_reduce I f C memory opening blank R n i L negate positive normal dataBlank retainedBlank
    (keyTape I f n i normal key second later) t mask ctrl ρ

open private OwfCommit.V19TrialDilation.memory_positive from V19TrialDilation

variable {C} in
private theorem terminalWord_law (L : Implementation C) (p : Option (Position C (P I f R) n)) :
    (V19HeavyPostMask.bornRead (nativeTerminal I f C R n i L negate positive)).run none p =
      V19ForcedCertificate.reflectedWords I f C R n i L negate positive p := by
  cases p with
  | none => rfl
  | some p =>
    ext x
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    let J := nativeTerminal I f C R n i L negate positive p.tape p.transcript p.control
    change (Quantum.law J p.state x).toReal = _
    have atom := V19ReadInstrument.native_atom I f C R n i L negate positive
      ⟨0,OwfCommit.V19TrialDilation.memory_positive C⟩ p x
    change ((V19ForcedCertificate.reflectedWords I f C R n i L negate positive (some p)) x).toReal =
      OpeningHybrid.born (effect J x) p.state.density at atom
    exact (V19PrivateRootTrial.law_effect J p.state x).trans atom.symm

private theorem fixedWord_reduce (tape : Tape (A I f) n) (t : Transcript) (mask : Message)
    (ctrl : C.Control) (ρ : State memory.dim) :
    Quantum.law (nativePostMask I f C₊ R n i (implementation C memory opening blank L)
      negate positive tape t mask ctrl) ρ =
    Quantum.law (nativePostMask I f C R n i L negate positive tape t mask ctrl) (memory.reducedState ρ) := by
  let U := implementation C memory opening blank L
  let big := nativeTerminal I f C₊ R n i U negate positive
  let small := nativeTerminal I f C R n i L negate positive
  change Quantum.law (V19HeavyPostMask.instrument I f R n i none big tape t mask ctrl) ρ =
    Quantum.law (V19HeavyPostMask.instrument I f R n i none small tape t mask ctrl) (memory.reducedState ρ)
  rw [postMask_law,postMask_law,← postPositions_reduce I f C memory opening blank R n i tape t mask ctrl ρ,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext p
  exact (terminalWord_law I f R n i negate positive U p).trans
    ((reflectedWords I f C memory opening blank R n i L negate positive p).trans
      (terminalWord_law I f R n i negate positive L (p.map drop)).symm)

/-- The actual native private root trial on a measured mask and any enlarged
posterior has the word law of the original trial on the reduced state. -/
theorem rootWord_law (t : Transcript) (mask : Message) (ctrl : C.Control) (ρ : State memory.dim) :
    Quantum.law (V19PrivateRootTrial.instrument I f C₊ R n i normal
        (implementation C memory opening blank L) negate positive t mask ctrl) ρ =
    Quantum.law (V19PrivateRootTrial.instrument I f C R n i normal L negate positive t mask ctrl)
      (memory.reducedState ρ) := by
  rw [V19PrivateRootTrial.instrument_law,V19PrivateRootTrial.instrument_law]
  apply congrArg (PMF.bind _)
  funext key
  apply congrArg (PMF.bind _)
  funext second
  apply congrArg (PMF.bind _)
  funext later
  exact fixedWord_reduce I f C memory opening blank R n i L negate positive
    (keyTape I f n i normal key second later) t mask ctrl ρ

end Continuation


section Source

open SourceStopExecution V19PrivateStopping RecorderInstrument V19HeavyParentInstrument
open private OwfCommit.V19HeavyPreparation.afterStop OwfCommit.V19HeavyPreparation.afterStop_law
  OwfCommit.V19HeavyPreparation.atMask from V19HeavyPreparation

private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
local notation "R₀" => V19Abort.rule I.wire f
local notation "Opened" => V19HeavyFreshTrial.Opened I f n
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (dataBlank : Fin C.memory) (retainedBlank : Fin memory.dim) (W : ℕ) [NeZero W]

/-- The root acts on the native memory, preserving the retained workspace.
The subsequent trial is compiled on the enlarged circuit using its actual
distinguisher unitary, its inverse, and the enlarged basis measurement. -/
def atMaskRecompiled (t : Transcript) (mask : Message) (ctrl : C.Control) :
    Instrument Opened memory.dim :=
  OwfCommit.V19HeavyPreparation.afterStop
    (V19HeavyWorkspaceSender.instrument memory ((factory i t mask ctrl).liveStopped W))
    (V19HeavyFreshTrial.fresh I f C₊ R₀ n i normal (implementation C memory opening blank L)
      negate positive retainedBlank t mask ctrl)

theorem atMaskRecompiled_law (t : Transcript) (mask : Message) (ctrl : C.Control) (ρ : State memory.dim) :
    Quantum.law (atMaskRecompiled I f C memory opening blank n i L negate positive normal
      factory retainedBlank W t mask ctrl) ρ =
    Quantum.law (V19HeavyWorkspaceSender.instrument memory
      (OwfCommit.V19HeavyPreparation.atMask I f C n normal factory positive L negate dataBlank W i t mask ctrl)) ρ := by
  rw [atMaskRecompiled,OwfCommit.V19HeavyPreparation.afterStop_law,V19HeavyWorkspaceContinuation.law_lift,
    OwfCommit.V19HeavyPreparation.atMask,OwfCommit.V19HeavyPreparation.afterStop_law,
    ← V19HeavyWorkspaceContinuation.measured_lift memory,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext z
  exact freshOpened I f C memory opening blank R₀ n i L negate positive normal dataBlank retainedBlank t mask ctrl z.2

/-- Recompile the physical sender continuation from the actual source cut,
through the parent messages, mask, root recorder, and reflection. -/
def sourceProgram (t : Transcript) (ctrl : C.Control) : Program Opened memory.dim :=
  withTerminal none
    (atMaskRecompiled I f C memory opening blank n i L negate positive normal factory retainedBlank W)
    (atCopy I f C₊ n normal i (some (t,ctrl)))

variable (DL : V19PrivateStopping.Recording (circuit C memory opening blank))

set_option maxHeartbeats 800000 in
theorem sourceProgram_law (p : Row DL) :
    let Q := sourceProgram I f C memory opening blank n i L negate positive normal factory retainedBlank W
      p.transcript p.control
    (Quantum.law Q.instrument p.state).map Q.report =
      V19HeavyWorkspaceContinuation.finishLifted C memory opening blank DL R₀ n none
        (OwfCommit.V19HeavyPreparation.atMask I f C n normal factory positive L negate dataBlank W i)
        (V19ParentJobCoins.jobs I.wire f n normal i)
        (V19FreshParent.sourceCut I.wire f n normal i)
        (V19PreKeyExecution.boundary (A I f) n i) (some p) := by
  dsimp only
  let T : Transcript → Message → C₊.Control → Instrument Opened C₊.memory :=
    atMaskRecompiled I f C memory opening blank n i L negate positive normal factory retainedBlank W
  let work := V19ParentJobCoins.jobs I.wire f n normal i
  let start := V19FreshParent.sourceCut I.wire f n normal i
  let cut := V19PreKeyExecution.boundary (A I f) n i
  let entry : Route C₊ := some (p.transcript,p.control)
  let M : Program (MaskRoute C₊) C₊.memory := V19HeavyParentInstrument.parentMask R₀ n work start cut entry
  let Q := withTerminal (none : Opened) T M
  have law := (Program.run_labels Q p.state).symm.trans (withTerminal_law DL none T M p.state p.memory)
  have row : restore DL p.memory (entry,p.state) = some p := by
    cases p
    rfl
  have parentLaw := parentMask_law DL R₀ n work start cut entry p.state p.memory
  rw [row] at parentLaw
  refine law.trans ?_
  rw [parentLaw]
  change PMF.bind (V19HeavyWorkspaceContinuation.parentMask C₊ DL R₀ n work start cut (some p)) _ =
    PMF.bind (V19HeavyWorkspaceContinuation.parentMask C₊ DL R₀ n work start cut (some p)) _
  apply congrArg (PMF.bind _)
  funext m
  cases m with
  | none =>
    change PMF.pure (none : Opened) = PMF.pure none
    rfl
  | some m =>
    dsimp only [Option.elim_some,T]
    exact atMaskRecompiled_law I f C memory opening blank n i L negate positive normal factory
      dataBlank retainedBlank W m.transcript m.packet m.control m.state

variable {T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
private abbrev Raw := V19RawSource.Raw T padded estimates seeds indices fingerprints
variable (ops : Copy I f n → Transcript → C.Control →
    Recorder.Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
open private OwfCommit.V19HeavyCutLaw.recording from V19HeavyCutLaw
local notation "observer" => (fun i t m c (_ : Raw (T := T) (padded := padded) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) => factory i t m c)
local notation "D₀" => (OwfCommit.V19HeavyCutLaw.recording I f C n normal ops init observer (W := W))

/-- At any actual source-cut state, native recompilation on the retained
workspace has the guarded finish law of the projected source row, including
aborts and the joint tuple of checked source openings. -/
theorem source_finish (c : Comp I f n) (save : DL.Memory → (D₀ c).Memory) (p : Row DL) :
    let Q := sourceProgram I f C memory opening blank n i L negate positive normal factory retainedBlank W
      p.transcript p.control
    (Quantum.law Q.instrument p.state).map Q.report =
      (V19HeavyCutLaw.finish I f C n normal ops init observer positive L negate c i (W := W)
        (some (V19HeavyWorkspaceContinuation.reduceRow C memory opening blank DL (D₀ c) save p))).map
          (V19HeavyFreshTrial.encode I f n i normal) := by
  let nativeBlank := project memory retainedBlank
  exact (sourceProgram_law I f C memory opening blank n i L negate positive normal factory
    nativeBlank retainedBlank W DL p).trans
      (V19HeavyWorkspaceContinuation.native_finish I f C n normal factory positive L negate nativeBlank W
        memory opening blank DL ops init c i save p)

end Source

end
end OwfCommit.V19HeavyReflectedMarginal









