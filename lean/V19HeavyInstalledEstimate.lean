import V19HeavyCyclicOperations
import V19HeavyWorkspaceContinuation
import V19HeavySourceEstimate
import V19PublicRepairSchedule

namespace OwfCommit.V19HeavyInstalledEstimate.NativeTransport

open Matrix CompilerTarget TwoPhaseCommitment NativeSenderOpening ProverInstruments
open PrefixExecution SourceStopExecution V19KeyInjection V19PublicKey
open V19HeavyWorkspaceSender
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19HeavyWorkspaceSender.step_map from V19HeavyWorkspaceSender
open private OwfCommit.V19GuessEffect.completed from V19GuessEffect
open private OwfCommit.V19GuessEffect.other_atom from V19GuessEffect
open private OwfCommit.V19MarkedDecomposition.shareIndex from V19MarkedDecomposition

private theorem boolLaw_ext {p q : PMF Bool} (same : (p true).toReal = (q true).toReal) : p = q := by
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top b) (q.apply_ne_top b)).mp
  cases b
  · rw [OwfCommit.V19GuessEffect.other_atom,OwfCommit.V19GuessEffect.other_atom,same]
  · exact same

variable {a w : ℕ} (L : Layout a w)

private theorem reduce_flip (b : Fin a → Bool) (ρ : Operator L.dim) :
    L.reduce (XorHybrid.phaseFlip (b ∘ Prod.fst ∘ L.coordinates) ρ) =
      XorHybrid.phaseFlip b (L.reduce ρ) := by
  ext x y : 1
  by_cases h : b x = b y <;> simp [Layout.reduce,XorHybrid.phaseFlip,h,← Finset.sum_neg_distrib]

private theorem reduce_dephase (b : Fin a → Bool) (ρ : Operator L.dim) :
    L.reduce (XorHybrid.dephase (b ∘ Prod.fst ∘ L.coordinates) ρ) =
      XorHybrid.dephase b (L.reduce ρ) := by
  ext x y : 1
  by_cases h : b x = b y <;> simp [Layout.reduce,XorHybrid.dephase,h]

private theorem reduce_phase (bs : List (Fin a → Bool)) (j : ℕ) (ρ : Operator L.dim) :
    L.reduce (OpeningHybrid.phaseBefore (bs.map fun b => b ∘ Prod.fst ∘ L.coordinates) j ρ) =
      OpeningHybrid.phaseBefore bs j (L.reduce ρ) := by
  induction bs generalizing j ρ with
  | nil => cases j <;> rfl
  | cons b bs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.map_cons,OpeningHybrid.phaseBefore,OpeningHybrid.phaseBefore,ih,reduce_flip]

private theorem reduce_selected (bs : List (Fin a → Bool)) (j : Fin bs.length)
    (ρ : Operator L.dim) (b : Bool) :
    L.reduce (OpeningHybrid.selectedState (bs.map fun bit => bit ∘ Prod.fst ∘ L.coordinates)
      ⟨j.val, by rw [List.length_map]; exact j.isLt⟩ ρ b) =
    OpeningHybrid.selectedState bs j (L.reduce ρ) b := by
  cases b
  · exact reduce_phase L bs j.val ρ
  · simp only [OpeningHybrid.selectedState,ite_true]
    have label : (bs.map fun bit => bit ∘ Prod.fst ∘ L.coordinates).get
          ⟨j.val, by rw [List.length_map]; exact j.isLt⟩ = bs.get j ∘ Prod.fst ∘ L.coordinates := by
      simp
    rw [label,reduce_dephase,reduce_phase]

variable (C : Circuit) (memory : Layout C.memory w) (opening : Layout C.output w) (blank : Fin w)
  (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule)

private abbrev P := R.protocol A.copies.protocol
local notation "C₊" => circuit C memory opening blank
local notation "drop" => forget C memory opening blank (P A R) n
local notation "LTest" => localTest C₊ (P A R) n
local notation "STest" => localTest C (P A R) n

private theorem labels_eq (p : Position C₊ (P A R) n) :
    A.copies.honestOpening.shareLabels (LTest p) n =
      (A.copies.honestOpening.shareLabels (STest (drop p)) n).map
        (fun b => b ∘ Prod.fst ∘ opening.coordinates) := by
  let H := A.copies.honestOpening
  let label (j : Fin (if H.normal n then H.componentsPred n+1 else 1)) (a : Fin C.output) :=
    ((H.decode n p.transcript (C.witness p.transcript p.control a)).map (fun data => data.shareVector j)).getD false
  change List.ofFn (fun j => label j ∘ Prod.fst ∘ opening.coordinates) = (List.ofFn label).map _
  rw [List.map_ofFn]
  rfl

private theorem effect_eq (p : Position C₊ (P A R) n) (negate : Bool) :
    OpeningHybrid.effect (LTest p) negate =
      opening.extend opening (OpeningHybrid.effect (STest (drop p)) negate) := by
  have test :
      (LTest p).effect = opening.extend opening (STest (drop p)).effect :=
    effect_extend opening (C.distinguish p.transcript p.control) true
  cases negate
  · simpa [OpeningHybrid.effect] using test
  · let E : Operator C.output := (STest (drop p)).effect
    have test' : (LTest p).effect = opening.extend opening E := test
    simp only [OpeningHybrid.effect,ite_true,test']
    change 1 - opening.extend opening E = opening.extend opening (1 - E)
    have sub : opening.extend opening ((1 : Operator C.output) - E) =
        opening.extend opening (1 : Operator C.output) - opening.extend opening E := by
      ext x y : 1
      simp only [Layout.extend, Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul]
    rw [sub,Layout.extend_one]

private theorem terminal_reduce (normal : A.normal n = true)
    (component : Fin (A.componentsPred n+1)) (negate measure : Bool)
    (p : Option (Position C₊ (P A R) n)) :
    V19OriginalGap.terminal A n R negate normal component measure p =
      V19OriginalGap.terminal A n R negate normal component measure (p.map drop) := by
  cases p with
  | none => rfl
  | some p =>
    let small := STest (drop p)
    let wide := LTest p
    let bs : List (Fin C.output → Bool) := A.copies.honestOpening.shareLabels small n
    let bsW : List (Fin opening.dim → Bool) := A.copies.honestOpening.shareLabels wide n
    let j : Fin bs.length := OwfCommit.V19MarkedDecomposition.shareIndex A n normal component small
    let jW : Fin bsW.length := OwfCommit.V19MarkedDecomposition.shareIndex A n normal component wide
    let wideQ : Operator opening.dim := wide.challengeState (P A R) n false
    let smallQ : Operator C.output := small.challengeState (P A R) n false
    apply boolLaw_ext
    change OpeningHybrid.probability (OpeningHybrid.share wide (P A R) n bsW negate jW measure) =
      OpeningHybrid.probability (OpeningHybrid.share small (P A R) n bs negate j measure)
    rw [OpeningHybrid.probability_share,OpeningHybrid.probability_share]
    have selected :
        opening.reduce (OpeningHybrid.selectedState bsW jW wideQ measure) =
          OpeningHybrid.selectedState bs j smallQ measure := by
      have same := labels_eq C memory opening blank A n R p
      change bsW = bs.map (fun bit => bit ∘ Prod.fst ∘ opening.coordinates) at same
      have state := local_challenge C memory opening blank (P A R) n p false
      change opening.reduce wideQ = smallQ at state
      have transport (ls : List (Fin opening.dim → Bool)) (k : Fin ls.length)
          (rows : ls = bs.map (fun bit => bit ∘ Prod.fst ∘ opening.coordinates)) (index : k.val = j.val) :
          opening.reduce (OpeningHybrid.selectedState ls k wideQ measure) =
            OpeningHybrid.selectedState bs j smallQ measure := by
        subst ls
        have ix : k = ⟨j.val, by rw [List.length_map]; exact j.isLt⟩ := Fin.ext index
        rw [ix, reduce_selected, state]
      exact transport bsW jW same rfl
    let ρW : Operator opening.dim := OpeningHybrid.selectedState bsW jW wideQ measure
    let ρ : Operator C.output := OpeningHybrid.selectedState bs j smallQ measure
    let E₀ : Operator C.output := OpeningHybrid.effect small negate
    have E : OpeningHybrid.effect wide negate = opening.extend opening E₀ :=
      effect_eq C memory opening blank A n R p negate
    have red : opening.reduce ρW = ρ := selected
    have tr := opening.reduce_trace (opening.extend opening E₀ * ρW)
    rw [Layout.reduce_left_mul,red] at tr
    unfold OpeningHybrid.born
    rw [E]
    exact congrArg Complex.re tr.symm

private theorem advance_reduce (j : ℕ) (p : Option (Position C₊ (P A R) n)) :
    (((process C₊ (P A R) n (R.valid n)).advance j p).map (Option.map drop)) =
      (process C (P A R) n (R.valid n)).advance j (p.map drop) := by
  cases p with
  | none => simp [Process.advance,PMF.pure_map]
  | some x => exact OwfCommit.V19HeavyWorkspaceSender.step_map C memory opening blank (P A R) n (R.valid n) j x

private theorem suffix_reduce (j len : ℕ) (p : Option (Position C₊ (P A R) n)) :
    (V19FirstHitContinuation.suffix A n R j p len).map (Option.map drop) =
      V19FirstHitContinuation.suffix A n R j (p.map drop) len := by
  induction len with
  | zero => simp [V19FirstHitContinuation.suffix,PMF.pure_map]
  | succ len ih =>
    rw [V19FirstHitContinuation.suffix,V19FirstHitContinuation.suffix,PMF.map_bind,← ih,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext x
    exact advance_reduce C memory opening blank A n R (j+len) x

private theorem completed_reduce (tape : Tape A n) (t : Transcript) (m : Message)
    (c : C.Control) (s : State memory.dim) :
    (OwfCommit.V19GuessEffect.completed (C := C₊) A n R tape t m c s).map drop =
      OwfCommit.V19GuessEffect.completed (C := C) A n R tape t m c (memory.reducedState s) := by
  simp only [OwfCommit.V19GuessEffect.completed,reply,exchange]
  split_ifs with h <;> simp [h,forget]

private theorem acceptance_reduce (normal : A.normal n = true) (component : Fin (A.componentsPred n+1))
    (negate : Bool) (i : Fin (A.copies.count n)) (tape : Tape A n) (t : Transcript)
    (m : Message) (c : C.Control) (s : State memory.dim) (measure : Bool) :
    V19GuessEffect.acceptanceAtTape (C := C₊) A n R negate normal component i tape t m c s measure =
      V19GuessEffect.acceptanceAtTape (C := C) A n R negate normal component i tape t m c
        (memory.reducedState s) measure := by
  rw [V19GuessEffect.acceptanceAtTape_law (C := C₊) A n R negate normal component i tape t m c s measure,
    V19GuessEffect.acceptanceAtTape_law (C := C) A n R negate normal component i tape t m c
      (memory.reducedState s) measure, ← completed_reduce C memory opening blank A n R tape t m c s,
    ← suffix_reduce C memory opening blank A n R,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext p
  exact terminal_reduce C memory opening blank A n R normal component negate measure p

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

private abbrev grid := V19Grid.schedule I.wire f
private abbrev rule := V19Abort.rule I.wire f
private abbrev forgetMask (m : V19SourceGuessEffect.Mask C₊) : V19SourceGuessEffect.Mask C :=
  ⟨m.transcript,m.packet,m.control,memory.reducedState m.state⟩

private theorem fair_reduce (normal : (grid I f).normal n = true) (component : Fin ((grid I f).componentsPred n+1))
    (i : Fin ((grid I f).copies.count n)) (negate : Bool) (m : V19SourceGuessEffect.Mask C₊) :
    V19SourceGuessEffect.scoreMask I f n (rule I f) normal i negate component (some m) =
      V19SourceGuessEffect.scoreMask I f n (rule I f) normal i negate component
        (some (forgetMask C memory opening blank m)) := by
  unfold V19SourceGuessEffect.scoreMask V19GuessEffect.fairGuess
  apply congrArg (PMF.bind _)
  funext z
  unfold V19GuessEffect.guessAtTape
  apply congrArg OpeningHybrid.guessLaw
  funext measure
  exact acceptance_reduce C memory opening blank (grid I f) n (rule I f) normal component negate i _ _ _ _ _ measure

private theorem H_reduce (normal : (grid I f).normal n = true) (i : Fin ((grid I f).copies.count n))
    (p : V19SourceGuessEffect.Pos I f n (rule I f) (C := C₊)) :
    (V19SourceGuessEffect.H I f n (rule I f) normal i p).map
        (Option.map (forgetMask C memory opening blank)) =
      V19SourceGuessEffect.H I f n (rule I f) normal i
        (forget C memory opening blank (P (grid I f) (rule I f)) n p) := by
  unfold V19SourceGuessEffect.H
  have suffix := suffix_reduce C memory opening blank (grid I f) n (rule I f)
    (V19SourceGuessEffect.sourceClock I f n normal i)
    (V19SourceGuessEffect.maskClock I f n i - V19SourceGuessEffect.sourceClock I f n normal i) (some p)
  simp only [Option.map_some] at suffix
  rw [PMF.map_bind, ← suffix,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext q
  rcases q with _ | q
  · simp [V19SourceGuessEffect.sendMask,PMF.pure_map]
  · let S := C.send (V19SourceGuessEffect.maskClock I f n i) q.transcript q.control
    let emitWide (x : Option (Message × C.Control × State memory.dim)) : Option (V19SourceGuessEffect.Mask C₊) :=
      x.map fun (msg,c,s) => ⟨q.transcript,msg,c,s⟩
    let emitSmall (x : Option (Message × C.Control × State C.memory)) : Option (V19SourceGuessEffect.Mask C) :=
      x.map fun (msg,c,s) => ⟨q.transcript,msg,c,s⟩
    change (((action memory S).run q.state).map emitWide).map (Option.map (forgetMask C memory opening blank)) =
      (S.run (memory.reducedState q.state)).map emitSmall
    rw [← action_run memory S q.state,PMF.map_comp,PMF.map_comp]
    apply congrArg (fun decode => ((action memory S).run q.state).map decode)
    funext x
    rcases x with _ | ⟨m,c,s⟩ <;> rfl

/-- The complete native source score transports through partial trace, including
the selected-share measurement on the output and the aborted paths. -/
theorem nativeTest_reduce (normal : (grid I f).normal n = true) (component : Fin ((grid I f).componentsPred n+1))
    (i : Fin ((grid I f).copies.count n)) (negate : Bool) (t : Transcript)
    (ctrl : C.Control) (s : State memory.dim) :
    V19HeavySourceRepairLaw.nativeTest I f C₊ n normal component i negate t ctrl s =
      V19HeavySourceRepairLaw.nativeTest I f C n normal component i negate t ctrl (memory.reducedState s) := by
  unfold V19HeavySourceRepairLaw.nativeTest
  apply congrArg (PMF.bind _)
  funext tape
  have h := H_reduce C memory opening blank n I f normal i ⟨tape,t,ctrl,s⟩
  change _ = V19SourceGuessEffect.H I f n (rule I f) normal i ⟨tape,t,ctrl,memory.reducedState s⟩ at h
  rw [← h, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext m
  rcases m with _ | m
  · rfl
  · exact fair_reduce C memory opening blank n I f normal component i negate m

end
end OwfCommit.V19HeavyInstalledEstimate.NativeTransport

/-! Install the source value estimator in the shared cyclic recorder and
interpret the local CMSZ probability bounds in the public repair schedule. -/
namespace OwfCommit.V19HeavyInstalledEstimate

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open SourceStopExecution SourceStopExecution.Recorder SourceRepairCost SourceRootReadout V19HeavySourceRepairLaw
open V19HeavyWorkspaceSender V19HeavySourceEstimate
open V19PublicRepairSchedule (η δ)
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 1800

private abbrev labels (pairs : ℕ) := 2*(pairs+1)+1

/-- Run the same terminal estimator on the state left by its first call. -/
def repeatLaw {d estimates : ℕ} (I : Instrument (Label estimates) d) (ρ : State d) :
    PMF (Label estimates × Label estimates) :=
  (Quantum.law I ρ).bind fun e => (Quantum.law I (Quantum.posterior I ρ e)).map (e, ·)

private theorem terminal_lift {d w sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
    (extra : Layout d w) (I : Instrument (Label estimates) d)
    (R : Operations sites padded extra.dim estimates seeds indices fingerprints Image)
    (installed : R.estimate = instrument extra I) (ρ : State extra.dim)
    (total : Quantum.law I (extra.reducedState ρ) none = 0) :
    terminalPair R ⟨true,ρ⟩ = repeatLaw I (extra.reducedState ρ) := by
  unfold terminalPair repeatLaw
  change (Quantum.law R.estimate ρ).bind _ = _
  rw [installed, ← V19HeavyWorkspaceContinuation.law_lift extra I ρ]
  let μ := Quantum.law (instrument extra I) ρ
  rw [← PMF.bindOnSupport_eq_bind μ, ← PMF.bindOnSupport_eq_bind μ]
  apply congrArg (PMF.bindOnSupport μ)
  funext e seen
  cases e with
  | none =>
    exfalso
    apply (PMF.mem_support_iff _ _).mp seen
    simpa only [μ,V19HeavyWorkspaceContinuation.law_lift extra I ρ] using total
  | some e =>
    change (Quantum.law R.estimate (Quantum.posterior R.estimate ρ (some e))).map _ = _
    rw [installed,V19HeavyWorkspaceContinuation.law_lift extra I,
      V19HeavyWorkspaceContinuation.posterior_lift extra I ρ _ seen]

section Installation

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Component := Fin ((A I f).componentsPred n+1)
private abbrev Repetition := Fin ((A I f).repetitionsPred n+1)

/-- The component is part of the public copy designation. -/
def component (i : Copy I f n) : Component I f n := ((A I f).copies.pair n i).1

theorem component_scheduled (c : Component I f n) (j : Repetition I f n) :
    component I f n (V19MarkedDecomposition.componentCopies (A I f) n c j) = c := by
  change (((A I f).copies.pair n) (((A I f).copies.pair n).symm (c,j))).1 = c
  rw [Equiv.apply_symm_apply]

variable (normal : (A I f).normal n = true) (sign : Bool) (pairs : ℕ)

/-- Compile a value estimate at a public source prefix. Neither the stop
number nor the future parent tape is an input. -/
def estimateAt (i : Copy I f n) (t : Transcript) (ctrl : C.Control) :
    Instrument (Label (labels pairs)) C.memory :=
  V19HeavySourceEstimate.Native.sourceEstimate I f C n normal (component I f n i) i sign t ctrl pairs

variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C)
  (blank : Fin C.memory) (W : ℕ) [NeZero W] (b slots ref : ℕ) [NeZero slots] (reference : Fin ref)

local notation "family" => V19HeavySharedRecorder.family I f C n normal factory positive L sign blank W
local notation "anchor" => V19HeavyCommonWorkspace.atPrefix family none
local notation "C₊" => V19HeavySharedRecorder.circuit I f C n normal factory positive L sign blank W slots ref reference
local notation "memory" => retainedLayout anchor slots ref

variable {padded : ℕ}

/-- The source operation used by the shared recorder, with the concrete
ValEst substituted for its estimate field. -/
def operations :=
  V19HeavyCyclicOperations.operations I f C n normal factory positive L sign blank W b
    (padded := padded) (estimates := labels pairs) slots ref reference (estimateAt I f C n normal sign pairs)

local notation "ops" => (operations I f C n normal sign pairs factory positive L blank W b slots ref reference
  (padded := padded))

theorem operations_estimate (repair) (i : Copy I f n) (t : Transcript) (ctrl : C.Control) :
    (ops repair i t ctrl).estimate = instrument memory (estimateAt I f C n normal sign pairs i t ctrl) := rfl

/-- Joint estimate label and reduced posterior, with no factorization
requirement on the state of the retained registers. -/
theorem measured_estimate (repair) (i : Copy I f n) (t : Transcript) (ctrl : C.Control) (ρ : State C₊.memory) :
    (V19RecorderInstrument.measured (ops repair i t ctrl).estimate ρ).map
        (fun p => (p.1,(memory).reducedState p.2)) =
      V19RecorderInstrument.measured (estimateAt I f C n normal sign pairs i t ctrl) ((memory).reducedState ρ) := by
  rw [operations_estimate]
  exact V19HeavyWorkspaceContinuation.measured_lift _ _ _

theorem estimate_law (repair) (i : Copy I f n) (t : Transcript) (ctrl : C.Control) (ρ : State C₊.memory) :
    Quantum.law (ops repair i t ctrl).estimate ρ =
      Quantum.law (estimateAt I f C n normal sign pairs i t ctrl) ((memory).reducedState ρ) := by
  rw [operations_estimate]
  exact V19HeavyWorkspaceContinuation.law_lift _ _ _

/-- CMSZ's repeat estimate can be compared on the ordinary sender register
with the same conditional posterior and the same two labels. -/
theorem terminal_pair (repair) (i : Copy I f n) (t : Transcript) (ctrl : C.Control) (ρ : State C₊.memory) :
    terminalPair (ops repair i t ctrl) ⟨true,ρ⟩ =
      repeatLaw (estimateAt I f C n normal sign pairs i t ctrl) ((memory).reducedState ρ) := by
  refine terminal_lift (memory) _ _ (operations_estimate I f C n normal sign pairs factory positive L
    blank W b slots ref reference repair i t ctrl) ρ ?_
  exact estimator_total _ _ _

/-- The estimate mean is the native source score on the sender's marginal.
The false controller flag has the original fair-guess value. -/
theorem estimate_mean_reduced (repair) (i : Copy I f n) (t : Transcript) (ctrl : C.Control) (s : Memory C₊.memory) :
    expectation (first (ops repair i t ctrl) s) (value pairs) = CompilerTarget.probability
      (fairScore (nativeTest I f C n normal (component I f n i) i sign t ctrl)
        ⟨s.alive,(memory).reducedState s.state⟩) := by
  cases h : s.alive with
  | false =>
    simp only [first,fairScore,h,Bool.false_eq_true,ite_false,expectation_pure,value]
    norm_num [CompilerTarget.probability,PMF.uniformOfFintype_apply]
  | true =>
    simp only [first,fairScore,h,ite_true]
    rw [estimate_law]
    exact V19HeavySourceEstimate.Native.sourceEstimate_unbiased I f C n normal _ i sign t ctrl pairs _

/-- Exact unbiasedness against the actual widened sender's continuation. -/
theorem estimate_mean (repair) (i : Copy I f n) (t : Transcript) (ctrl : C.Control) (s : Memory C₊.memory) :
    expectation (first (ops repair i t ctrl) s) (value pairs) = CompilerTarget.probability
      (fairScore (nativeTest I f C₊ n normal (component I f n i) i sign t ctrl) s) := by
  rw [estimate_mean_reduced]
  cases h : s.alive
  · simp [fairScore,h]
  · simp only [fairScore,h,ite_true]
    have same := V19HeavyInstalledEstimate.NativeTransport.nativeTest_reduce C (memory)
      (Layout.product C.output (retainedCount anchor slots ref))
      (retainedBlank anchor slots ref reference) n I f normal (component I f n i) i sign t ctrl s.state
    exact congrArg CompilerTarget.probability same.symm

end Installation

section LocalRepair

variable {sites padded d seeds indices fingerprints : ℕ} {Image : Type}
  {pairs : ℕ} (R : Operations sites padded d (labels pairs) seeds indices fingerprints Image)

/-- Undo the affine score decoding so that tolerances are those for
the raw CMSZ repetition fraction. -/
def rawValue (pairs : ℕ) (a : Label (labels pairs)) : ℝ := (value pairs a+1/2)/2

private theorem bad_event (μ : PMF (Label (labels pairs) × Label (labels pairs))) (t : ℝ) :
    eventProb μ (fun a => 2*t < |value pairs a.1-value pairs a.2|) =
      eventProb μ (fun a => t < |rawValue pairs a.1-rawValue pairs a.2|) := by
  have decode (a : Label (labels pairs)) : value pairs a = 2*rawValue pairs a-1/2 := by
    unfold rawValue
    ring
  have identity : (fun a : Label (labels pairs) × Label (labels pairs) => (id a.1,id a.2)) = id := by
    funext a
    cases a
    rfl
  simpa only [identity,PMF.map_id] using FixedSeed.affine_pair_tail μ id (value pairs) (rawValue pairs) decode t

/-- Local CMSZ repeat (4.9(iii)) and estimate-repair-estimate (4.10)
tails on the live branches of the actual operations. The repair premise
  uses the physical coarse measurement at each fixed seed, with its failure
  bin included. Instantiating these tails requires the CMSZ estimation
  cutoff for the decoded tolerance and the physical ValRepair channel at
  the corresponding positive repair cutoff. -/
structure LocalCMSZ (N : ℕ) : Prop where
  repeat_estimate : ∀ ρ : State d,
    eventProb (terminalPair R ⟨true,ρ⟩)
      (fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|) ≤ δ N
  after_repair : ∀ (ρ : State d) (slot : Fin padded) (seed : Fin seeds),
    eventProb (FixedSeed.repairedPairSeed R ⟨true,ρ⟩ slot seed)
      (fun a => η N < |rawValue pairs a.1-rawValue pairs a.2|) ≤
        V19PublicRepairSchedule.failure (Fintype.card (Record indices fingerprints)) N

private theorem nonneg_eta (N : ℕ) : 0 ≤ η N := inv_nonneg.mpr (Nat.cast_nonneg N)

private theorem nonneg_failure (N : ℕ) :
    0 ≤ V19PublicRepairSchedule.failure (Fintype.card (Record indices fingerprints)) N := by
  unfold V19PublicRepairSchedule.failure δ η
  positivity

private theorem dead_terminal (ρ : State d) :
    terminalPair R ⟨false,ρ⟩ = PMF.pure (none,none) := by
  simp [terminalPair,first,postEstimate,PMF.pure_map]

open private OwfCommit.V19HeavySourceEstimate.FixedSeed.afterFirst
  OwfCommit.V19HeavySourceEstimate.FixedSeed.event_expectation from V19HeavySourceEstimate

private theorem dead_repair (ρ : State d) (slot : Fin padded) (seed : Fin seeds) :
    FixedSeed.repairedPairSeed R ⟨false,ρ⟩ slot seed = PMF.pure (none,none) := by
  simp [FixedSeed.repairedPairSeed,FixedSeed.drawSeed,
    OwfCommit.V19HeavySourceEstimate.FixedSeed.afterFirst,first,Operations.advance,PMF.pure_map]

private theorem zero_discrepancy {t : ℝ} (ht : 0 ≤ t) :
    eventProb (PMF.pure (none,none) : PMF (Label (labels pairs) × Label (labels pairs)))
      (fun a => t < |value pairs a.1-value pairs a.2|) = 0 := by
  rw [OwfCommit.V19HeavySourceEstimate.FixedSeed.event_expectation,expectation_pure]
  simp [not_lt_of_ge ht]

variable [Nonempty (Fin seeds)]

/-- Translate the two local CMSZ assertions into the controller-aware
source interface. No conditioning on successful estimates or repairs. -/
def estimatorBounds (test : State d → PMF Bool) (N : ℕ)
    (mean : ∀ s, expectation (first R s) (value pairs) = CompilerTarget.probability (fairScore test s))
    (localCMSZ : LocalCMSZ R N) :
    EstimatorBounds R test (η N) (δ N)
      (V19PublicRepairSchedule.failure (Fintype.card (Record indices fingerprints)) N) := by
  refine ⟨value pairs,value_range pairs,nonneg_eta N,nonneg_failure N,mean,?_,?_⟩
  · rintro ⟨alive,ρ⟩
    cases alive
    · rw [dead_terminal,zero_discrepancy (nonneg_eta N)]
      exact sq_nonneg _
    · have law := bad_event (terminalPair R ⟨true,ρ⟩) (η N/2)
      rw [show 2*(η N/2) = η N by ring] at law
      rw [law]
      exact localCMSZ.repeat_estimate ρ
  · rintro ⟨alive,ρ⟩ slot
    apply FixedSeed.repairedPair_tail_of_fixed_seed
    intro seed
    cases alive
    · rw [dead_repair,zero_discrepancy (mul_nonneg (by norm_num) (nonneg_eta N))]
      exact nonneg_failure N
    · rw [bad_event]
      exact localCMSZ.after_repair ρ slot seed

end LocalRepair

section Public

open V19PublicModel (Recorder)
open V19PrivateStopping
open private OwfCommit.V19PublicModel.Recorder.D from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I f).normal n = true) (sign : Bool) (pairs : ℕ)
  {Ω E Y Z : Type} [Fintype Ω] [Fintype E] [Fintype Y] [Fintype Z]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (blank : Fin C.memory)
  (trialsPred stopsPred paddedPred b slots ref : ℕ) [NeZero slots] (reference : Fin ref)

local notation "Trials" => (trialsPred+1)
local notation "Padded" => (paddedPred+1)
local notation "family" => V19HeavySharedRecorder.family I f C n normal factory positive L sign blank Trials
local notation "anchor" => V19HeavyCommonWorkspace.atPrefix family none
local notation "C₊" => V19HeavySharedRecorder.circuit I f C n normal factory positive L sign blank Trials slots ref reference
local notation "memory" => retainedLayout anchor slots ref
local notation "Ops₊" => (operations I f C n normal sign pairs factory positive L blank Trials b slots ref reference
  (padded := Padded))

private abbrev operationInput {X : Sort u} {Y : Sort v} (_ : X → Y) := X

/-- The public recorder with the installed cyclic source estimator. Its root
program and the physical local repair family are supplied separately. -/
def recorder (repair : operationInput Ops₊) :=
  @V19PublicModel.Recorder.mk d F I f n normal sign C₊ trialsPred stopsPred paddedPred (labels pairs) b
    Y Z ‹Fintype Y› ‹Fintype Z› (Ops₊ repair)

local notation "assemble" => (recorder I f C n normal sign pairs factory positive L blank
  trialsPred stopsPred paddedPred b slots ref reference (Y := Y) (Z := Z))

local notation "copyOf" => (V19MarkedDecomposition.componentCopies (A I f) n)

set_option maxHeartbeats 800000 in
/-- The source field of `V19PublicRepairSchedule.Repair` for the installed
recorder. The only probability bounds supplied here are the two local CMSZ
pair tails. -/
def sourceField (repair : operationInput Ops₊)
    (initial : operationInput (assemble repair))
    (base : operationInput (assemble repair initial))
    (reflects : operationInput (assemble repair initial base))
    (N : ℕ) :
    let Q := assemble repair initial base reflects
    ∀ (_repeat_tail : ∀ (i : Copy I f n) (t : Transcript) (ctrl : C.Control) (ρ : State C.memory),
      eventProb (repeatLaw (estimateAt I f C n normal sign pairs i t ctrl) ρ)
        (fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|) ≤ δ N)
    (_repair_tail : ∀ (c : Component I f n) (j : Repetition I f n) (p : Row (Q.D c)),
      some p ∈ (V19HeavyCapturedCut.before I f Q.circuit n normal Q.ops
        Q.initial Q.base c (copyOf c j) (W := Q.W)).support →
      ∀ (ρ : State Q.circuit.memory) (slot : Fin Q.padded)
        (seed : Fin (2^V19SourceExtraction.fingerprintBits (d n) Q.b)),
      eventProb (FixedSeed.repairedPairSeed (Q.ops (copyOf c j) p.transcript p.control) ⟨true,ρ⟩ slot seed)
        (fun a => η N < |rawValue pairs a.1-rawValue pairs a.2|) ≤
          V19PublicRepairSchedule.failure (V19PublicRepairSchedule.sourceBins Q) N)
    (c : Component I f n) (j : Repetition I f n) (p : Row (Q.D c))
    (_hp : some p ∈ (V19HeavyCapturedCut.before I f Q.circuit n normal Q.ops
      Q.initial Q.base c (copyOf c j) (W := Q.W)).support),
    EstimatorBounds (Q.ops (copyOf c j) p.transcript p.control)
      (nativeTest I f Q.circuit n normal c (copyOf c j)
        sign p.transcript p.control)
      (η N) (δ N) (V19PublicRepairSchedule.failure (V19PublicRepairSchedule.sourceBins Q) N) := by
  intro Q repeat_tail repair_tail c j p hp
  let i := copyOf c j
  have ci : component I f n i = c := component_scheduled I f n c j
  have bins := V19PublicRepairSchedule.sourceBins_eq Q
  rw [← bins]
  refine estimatorBounds _ _ _ ?_ ⟨?_,?_⟩
  · intro s
    change expectation (first (Ops₊ repair i p.transcript p.control) s) (value pairs) =
      CompilerTarget.probability (fairScore (nativeTest I f C₊ n normal c i sign p.transcript p.control) s)
    have mean := estimate_mean I f C n normal sign pairs factory positive L blank
      Trials b slots ref reference (padded := Padded) repair i p.transcript p.control s
    simpa only [ci] using mean
  · intro ρ
    let ctrl : C.Control := p.control
    let state : State C₊.memory := ρ
    let bad : Label (labels pairs) × Label (labels pairs) → Prop :=
      fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|
    change eventProb (terminalPair (Ops₊ repair i p.transcript ctrl) ⟨true,state⟩) bad ≤ δ N
    have pair := terminal_pair I f C n normal sign pairs factory positive L blank
      Trials b slots ref reference (padded := Padded) repair i p.transcript ctrl state
    rw [pair]
    exact repeat_tail i p.transcript ctrl ((memory).reducedState state)
  · intro ρ slot seed
    rw [bins]
    exact repair_tail c j p hp ρ slot seed

end Public

end
end OwfCommit.V19HeavyInstalledEstimate
