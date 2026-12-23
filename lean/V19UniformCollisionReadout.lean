import V19UniformCollisionBackend
import V19ReadInstrument
import V19HeavyWitnessInstrument

/-! The targeted branch-one terminal reads a share, reflects only on the
target share, then measures the surviving workspace coordinate. -/
namespace OwfCommit.V19UniformCollisionReadout

open Matrix ClassicalInteraction CompilerTarget TwoPhaseCommitment NativeSenderOpening ProverInstruments
open V19NativeTrial V19OpeningReadout V19PhysicalReadout V19ReadInstrument
open SourceStopExecution
open V19KeyInjection V19PublicKey V19HeavyParentInstrument
open scoped Classical ENNReal ComplexOrder
noncomputable section

open private OwfCommit.V19ReadInstrument.gram OwfCommit.V19ReadInstrument.select_star OwfCommit.V19ReadInstrument.select_sq
  OwfCommit.V19ReadInstrument.complement_gram OwfCommit.V19ReadInstrument.reflect_iso
  OwfCommit.V19ReadInstrument.gram_comp OwfCommit.V19ReadInstrument.phase_iso from V19ReadInstrument
open private OwfCommit.V19OpeningReadout.Row.labels from V19OpeningReadout
open private OwfCommit.V19HeavyWitnessInstrument.option_pmf_ext from V19HeavyWitnessInstrument
open private OwfCommit.V19PhysicalReadout.targetBit OwfCommit.V19PhysicalReadout.coordinateMass
  OwfCommit.V19PhysicalReadout.word OwfCommit.V19PhysicalReadout.attempt OwfCommit.V19PhysicalReadout.gate
  OwfCommit.V19PhysicalReadout.outcomes from V19PhysicalReadout

section Instrument

variable {A : TwoPhaseCommitment.Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
  {test : OpeningTest} (D : V19OpeningReadout.Row A R n i test) (G : Dilation test.dim)

private abbrev space := test.dim * G.workspace
private abbrev Rect (p q : ℕ) := Matrix (Fin q) (Fin p) ℂ
private abbrev verify : Operator test.dim := EdgeDephasing.selectionProjector D.accepted
private abbrev all : Operator (space G) := EdgeDephasing.selectionProjector (D.accepted ∘ system)
private abbrev sector (b : Bool) : Operator (space G) := EdgeDephasing.selectionProjector (D.pick b ∘ system)
private abbrev initializedGate : Rect test.dim (space G) :=
  G.init * phaseProduct (A.copies.honestOpening.shareLabels test n) D.shareIndex.val * verify D
private abbrev selected (b : Bool) : Rect test.dim (space G) := sector D G b * initializedGate D G

private def rotated (target b : Bool) : Rect test.dim (space G) :=
  if b = target then reflect G * selected D G b else selected D G b

private def keep (target b : Bool) : Operator (space G) :=
  if b = target then sector D G (!b) else 1

private def coordinate (j : Fin (space G)) : Operator (space G) := diagonal (fun k => if k = j then 1 else 0)

private theorem coords (K : Rect test.dim (space G)) :
    (∑ j, OwfCommit.V19ReadInstrument.gram (coordinate G j * K)) = OwfCommit.V19ReadInstrument.gram K := by
  have resolution : (∑ j, OwfCommit.V19ReadInstrument.gram (coordinate G j)) = 1 := by
    ext x y : 1
    simp only [OwfCommit.V19ReadInstrument.gram,coordinate,Matrix.sum_apply,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    by_cases same : x = y
    · subst y
      simp
    · simp [Matrix.one_apply_ne same,same]
  simp_rw [OwfCommit.V19ReadInstrument.gram_comp]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,resolution,Matrix.mul_one]

private theorem sum_sectors : (∑ b : Bool, sector D G b) = all D G := by
  ext j k : 1
  by_cases same : j = k
  · subst k
    cases accepted : D.accepted (system j) <;>
      cases bit : (OwfCommit.V19OpeningReadout.Row.labels (A := A) (n := n) (test := test))[D.shareIndex.val] (system j) <;>
        simp [sector,all,EdgeDephasing.selectionProjector,V19OpeningReadout.Row.pick,accepted,bit]
  · simp [sector,all,EdgeDephasing.selectionProjector,same]

private theorem keep_projector (target b : Bool) :
    (keep D G target b)ᴴ = keep D G target b ∧ keep D G target b * keep D G target b = keep D G target b := by
  by_cases h : b = target
  · simp only [keep,h,ite_true]
    exact ⟨OwfCommit.V19ReadInstrument.select_star _,OwfCommit.V19ReadInstrument.select_sq _⟩
  · simp [keep,h]

private theorem rotated_gram (target b : Bool) : OwfCommit.V19ReadInstrument.gram (rotated D G target b) = OwfCommit.V19ReadInstrument.gram (selected D G b) := by
  by_cases h : b = target
  · rw [rotated,ite_eq_left h,OwfCommit.V19ReadInstrument.gram_comp,OwfCommit.V19ReadInstrument.reflect_iso,Matrix.mul_one]
  · rw [rotated,ite_eq_right h]

abbrev Path (m : ℕ) := Option (Option (Bool × Option (Fin m)))

/-- Includes a failed opening, an empty share sector, and rejection after
the opposite-share check, in addition to each successful coordinate. -/
def physicalKraus (target : Bool) : Path (space G) → Rect test.dim (space G)
  | none => G.init * (1 - verify D)
  | some none => (1 - all D G) * initializedGate D G
  | some (some (b,none)) => (1 - keep D G target b) * rotated D G target b
  | some (some (b,some j)) => coordinate G j * (keep D G target b * rotated D G target b)

set_option maxHeartbeats 800000 in
theorem physical_complete (target : Bool) : (∑ p, OwfCommit.V19ReadInstrument.gram (physicalKraus D G target p)) = 1 := by
  have fail : OwfCommit.V19ReadInstrument.gram (G.init * (1 - verify D)) = 1 - verify D := by
    rw [OwfCommit.V19ReadInstrument.gram_comp,show OwfCommit.V19ReadInstrument.gram G.init = 1 from G.init_iso,Matrix.mul_one]
    exact OwfCommit.V19ReadInstrument.complement_gram (OwfCommit.V19ReadInstrument.select_star _) (OwfCommit.V19ReadInstrument.select_sq _)
  have init : OwfCommit.V19ReadInstrument.gram (initializedGate D G) = verify D := by
    change OwfCommit.V19ReadInstrument.gram ((G.init * _) * verify D) = _
    rw [OwfCommit.V19ReadInstrument.gram_comp,OwfCommit.V19ReadInstrument.gram_comp,show OwfCommit.V19ReadInstrument.gram G.init = 1 from G.init_iso,Matrix.mul_one]
    change (verify D)ᴴ * OwfCommit.V19ReadInstrument.gram (phaseProduct _ _) * verify D = _
    rw [OwfCommit.V19ReadInstrument.phase_iso,Matrix.mul_one,show (verify D)ᴴ = verify D from OwfCommit.V19ReadInstrument.select_star _]
    exact OwfCommit.V19ReadInstrument.select_sq _
  have share (b : Bool) : OwfCommit.V19ReadInstrument.gram ((1 - keep D G target b) * rotated D G target b) +
      ∑ j, OwfCommit.V19ReadInstrument.gram (coordinate G j * (keep D G target b * rotated D G target b)) =
      (initializedGate D G)ᴴ * sector D G b * initializedGate D G := by
    rw [coords,OwfCommit.V19ReadInstrument.gram_comp,OwfCommit.V19ReadInstrument.gram_comp,OwfCommit.V19ReadInstrument.complement_gram (keep_projector D G target b).1 (keep_projector D G target b).2,
      show OwfCommit.V19ReadInstrument.gram (keep D G target b) = keep D G target b from by
        change (keep D G target b)ᴴ * keep D G target b = keep D G target b
        rw [show (keep D G target b)ᴴ = _ from (keep_projector D G target b).1]
        exact (keep_projector D G target b).2,
      ← Matrix.add_mul,← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
    change OwfCommit.V19ReadInstrument.gram (rotated D G target b) = _
    rw [rotated_gram,OwfCommit.V19ReadInstrument.gram_comp,show OwfCommit.V19ReadInstrument.gram (sector D G b) = sector D G b from by
      change (sector D G b)ᴴ * sector D G b = sector D G b
      rw [show (sector D G b)ᴴ = sector D G b from OwfCommit.V19ReadInstrument.select_star _]; exact OwfCommit.V19ReadInstrument.select_sq _]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,physicalKraus,share,fail]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,sum_sectors,OwfCommit.V19ReadInstrument.gram_comp,
    OwfCommit.V19ReadInstrument.complement_gram (OwfCommit.V19ReadInstrument.select_star _) (OwfCommit.V19ReadInstrument.select_sq _),← Matrix.add_mul,← Matrix.mul_add,
    sub_add_cancel,Matrix.mul_one]
  change 1 - verify D + OwfCommit.V19ReadInstrument.gram (initializedGate D G) = _
  rw [init,sub_add_cancel]

def readCoordinate (target : Bool) : Read (Option (Bool × Fin (space G))) test.dim (space G) where
  size := Fintype.card (Path (space G))
  kraus k := physicalKraus D G target ((Fintype.equivFin (Path (space G))).symm k)
  report k := ((Fintype.equivFin (Path (space G))).symm k).bind fun p =>
    p.bind fun (b,out) => out.map (b,·)
  complete := by
    rw [← (Fintype.equivFin (Path (space G))).sum_comp]
    simpa only [Equiv.symm_apply_apply] using physical_complete D G target

private theorem readCoordinate_effect (target b : Bool) (j : Fin (space G)) :
    (readCoordinate D G target).effect (some (b,j)) = OwfCommit.V19ReadInstrument.gram (physicalKraus D G target (some (some (b,some j)))) := by
  unfold Read.effect readCoordinate
  dsimp only
  rw [← (Fintype.equivFin (Path (space G))).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Option.bind_none,Option.bind_some,Option.map_none,Option.map_some,reduceCtorEq,
    ite_false,zero_add,Option.some.injEq,Prod.mk.injEq]
  rw [Finset.sum_eq_single b]
  · simp only [true_and]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ ne; simp [ne]
    · simp
  · intro b' _ ne; simp [ne]
  · simp

private theorem coordinate_trace (K : Rect test.dim (space G)) (ρ : Operator test.dim) (j : Fin (space G)) :
    (coordinate G j * K * ρ * (coordinate G j * K)ᴴ).trace.re = ((K * ρ * Kᴴ) j j).re := by
  have mask : coordinate G j = EdgeDephasing.selectionProjector (fun k => decide (k = j)) := by
    ext x y : 1
    simp only [coordinate,EdgeDephasing.selectionProjector,decide_eq_true_eq]
  let P := coordinate G j
  have regroup : P * K * ρ * (P * K)ᴴ = P * (K * ρ * Kᴴ) * Pᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  change (P * K * ρ * (P * K)ᴴ).trace.re = _
  rw [regroup,show P = _ from mask,← EdgeDephasing.selection_eq_conjugation]
  simp [Matrix.trace,Matrix.diag,EdgeDephasing.selection]

private theorem bare_success (target b : Bool) :
    keep D G target b * rotated D G target b =
      OwfCommit.V19PhysicalReadout.attempt D G target b * initializedGate D G := by
  by_cases h : b = target <;>
    simp [keep,rotated,selected,initializedGate,OwfCommit.V19PhysicalReadout.attempt,
      OwfCommit.V19PhysicalReadout.gate,h,Matrix.mul_assoc]

private theorem initialized_density :
    initializedGate D G * test.state * (initializedGate D G)ᴴ = G.prepare (D.selected false) := by
  have verified : test.challengeState (R.protocol A.copies.protocol) n false =
      EdgeDephasing.selection D.accepted test.state := by
    ext a c : 1
    simp [OpeningTest.challengeState,EdgeDephasing.selection,V19OpeningReadout.Row.accepted,D.transcript_eq]
  simp only [V19PhysicalReadout.Dilation.prepare,V19OpeningReadout.Row.selected,
    OpeningHybrid.selectedState,Bool.false_eq_true,↓reduceIte,verified,phaseBefore_eq,
    EdgeDephasing.selection_eq_conjugation,initializedGate,verify,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem success_atom {m : ℕ} (pre : OutputChannel.Channel m test.dim) (target b : Bool)
    (s : State m) (state_eq : pre.apply s.density = test.state) (j : Fin (space G)) (blank : Fin m) :
    Quantum.law (((readCoordinate D G target).afterChannel pre).asInstrument blank) s (some (b,j)) =
      ENNReal.ofReal ((((OwfCommit.V19PhysicalReadout.attempt D G target b) * G.prepare (D.selected false) *
        (OwfCommit.V19PhysicalReadout.attempt D G target b)ᴴ) j j).re) := by
  rw [Quantum.law_apply]
  have rotate (K : Operator m) : (K * s.density * Kᴴ).trace = (Kᴴ * K * s.density).trace :=
    Matrix.trace_mul_cycle K s.density Kᴴ
  simp_rw [Matrix.trace_sum,rotate]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,Read.asInstrument_effect,Read.afterChannel_effect,readCoordinate_effect]
  rw [← pre.trace_dual,state_eq,← Matrix.trace_mul_cycle]
  change ENNReal.ofReal (coordinate G j * (keep D G target b * rotated D G target b) * test.state *
    (coordinate G j * (keep D G target b * rotated D G target b))ᴴ).trace.re = _
  rw [coordinate_trace,bare_success D G target b,Matrix.conjTranspose_mul]
  rw [← initialized_density]
  simp only [Matrix.mul_assoc]

end Instrument

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {C : Circuit} {R : PublicStop.Rule} {n : ℕ}
private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A (I := I) (f := f)).copies.protocol
variable {i : Fin ((A (I := I) (f := f)).copies.count n)}

theorem readout_law {test : OpeningTest} (D : V19OpeningReadout.Row (A (I := I) (f := f)) R n i test)
    (G : Dilation test.dim) (positive : 1 ≤ n) (a : Bits (F.width n)) {m : ℕ}
    (pre : OutputChannel.Channel m test.dim) (s : State m) (state_eq : pre.apply s.density = test.state)
    (blank : Fin m) :
    let b := OwfCommit.V19PhysicalReadout.targetBit D positive a
    Quantum.law (((readCoordinate D G b).afterChannel pre).asInstrument blank) s =
      OwfCommit.V19PhysicalReadout.outcomes D G positive a := by
  dsimp only
  apply OwfCommit.V19HeavyWitnessInstrument.option_pmf_ext
  rintro ⟨b,j⟩
  have atom := success_atom D G pre (OwfCommit.V19PhysicalReadout.targetBit D positive a) b s state_eq j blank
  rw [atom]
  unfold OwfCommit.V19PhysicalReadout.outcomes
  rw [PMF.ofFintype_apply]
  rfl

def rowCode {test : OpeningTest} (D : V19OpeningReadout.Row (A (I := I) (f := f)) R n i test)
    (G : Dilation test.dim) (positive : 1 ≤ n) (a : Bits (F.width n)) {m : ℕ}
    (pre : OutputChannel.Channel m test.dim) (blank : Fin m) : Program (Option (Bits (F.width n))) m :=
  let b := OwfCommit.V19PhysicalReadout.targetBit D positive a
  (Program.ofInstrument (((readCoordinate D G b).afterChannel pre).asInstrument blank)).continueWith fun out =>
    Program.pure (out.bind fun z => OwfCommit.V19PhysicalReadout.word D G positive z.2) _

theorem row_run {test : OpeningTest} (D : V19OpeningReadout.Row (A (I := I) (f := f)) R n i test)
    (G : Dilation test.dim) (positive : 1 ≤ n) (a : Bits (F.width n)) {m : ℕ}
    (pre : OutputChannel.Channel m test.dim) (s : State m) (state_eq : pre.apply s.density = test.state)
    (blank : Fin m) :
    ((rowCode D G positive a pre blank).run s).map Prod.fst = response D G positive a := by
  unfold rowCode response
  rw [Program.run_continueWith,Program.run_ofInstrument,V19RecorderInstrument.measured,PMF.map_bind,PMF.bind_map]
  simp only [Program.run_pure,PMF.pure_map,Function.comp_def]
  rw [readout_law D G positive a pre s state_eq blank]
  rfl

variable (I f C R n i) (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

private abbrev TestPosition := Position C (P (I := I) (f := f) (R := R)) n

private def parsedCode (tape : Tape (A (I := I) (f := f)) n) (t : Transcript) (c : C.Control) (σ : State C.memory)
    (normal : (A (I := I) (f := f)).normal n = true)
    (head : CopySetup.Header ((A (I := I) (f := f)).inputPred n) ((A (I := I) (f := f)).setup n).keyWidth)
    (header : ((A (I := I) (f := f)).setup n).parseHeader (r₁ := (A (I := I) (f := f)).firstRounds n)
      ((A (I := I) (f := f)).copies.readCopy n t i) = some head) (first : head.second = false)
    (seed : Bits ((A (I := I) (f := f)).setup n).seedWidth) (mask : Bool)
    (packet : ((A (I := I) (f := f)).setup n).recordedBranch1Mask (r₁ := (A (I := I) (f := f)).firstRounds n)
      ((A (I := I) (f := f)).copies.readCopy n t i) = some (seed,mask))
    (a : Bits (F.width n)) (blank : Fin C.memory) : Program (Option (Bits (F.width n))) C.memory :=
  let p : TestPosition I f C R n := ⟨tape,t,c,σ⟩
  let row : V19OpeningReadout.Row (A (I := I) (f := f)) R n i (localTest C _ n p) :=
    ⟨t,fun _ => rfl,normal,head,header,first,seed,mask,packet⟩
  let G := V19InstrumentReflection.ofUnitary C _ n p negate (L.implement t c) (L.initialized t c)
  rowCode row G.gates positive a (C.prepare t c) blank

set_option maxHeartbeats 1000000 in
private theorem parsedCode_state (tape : Tape (A (I := I) (f := f)) n) (t : Transcript) (c : C.Control)
    (σ τ : State C.memory) (normal : (A (I := I) (f := f)).normal n = true)
    (head : CopySetup.Header ((A (I := I) (f := f)).inputPred n) ((A (I := I) (f := f)).setup n).keyWidth)
    (header : ((A (I := I) (f := f)).setup n).parseHeader (r₁ := (A (I := I) (f := f)).firstRounds n)
      ((A (I := I) (f := f)).copies.readCopy n t i) = some head) (first : head.second = false)
    (seed : Bits ((A (I := I) (f := f)).setup n).seedWidth) (mask : Bool)
    (packet : ((A (I := I) (f := f)).setup n).recordedBranch1Mask (r₁ := (A (I := I) (f := f)).firstRounds n)
      ((A (I := I) (f := f)).copies.readCopy n t i) = some (seed,mask))
    (a : Bits (F.width n)) (blank : Fin C.memory) :
    parsedCode I f C R n i L negate positive tape t c σ normal head header first seed mask packet a blank =
      parsedCode I f C R n i L negate positive tape t c τ normal head header first seed mask packet a blank := by
  let G : Dilation C.output := V19InstrumentReflection.gates (C.distinguish t c) (L.implement t c) (!negate)
  let p (s : State C.memory) : TestPosition I f C R n := ⟨tape,t,c,s⟩
  let row (s : State C.memory) : V19OpeningReadout.Row (A (I := I) (f := f)) R n i (localTest C _ n (p s)) :=
    ⟨t,fun _ => rfl,normal,head,header,first,seed,mask,packet⟩
  let target := OwfCommit.V19PhysicalReadout.targetBit (row σ) positive a
  have targetEq : OwfCommit.V19PhysicalReadout.targetBit (row τ) positive a = target := rfl
  have acceptEq : (row σ).accepted = (row τ).accepted := by
    funext j
    rfl
  have labelsEq : (A (I := I) (f := f)).copies.honestOpening.shareLabels (localTest C _ n (p σ)) n =
      (A (I := I) (f := f)).copies.honestOpening.shareLabels (localTest C _ n (p τ)) n := by
    unfold HonestOpeningRealization.shareLabels
    rfl
  have pickEq (b : Bool) : (row σ).pick b = (row τ).pick b := by
    funext j
    unfold V19OpeningReadout.Row.pick
    dsimp only [OwfCommit.V19OpeningReadout.Row.labels,V19OpeningReadout.Row.shareIndex]
    erw [congrFun acceptEq j]
    rfl
  have initEq : initializedGate (row σ) G = initializedGate (row τ) G := by
    unfold initializedGate verify
    erw [acceptEq,labelsEq]
    rfl
  have keepEq (b : Bool) : keep (row σ) G target b = keep (row τ) G target b := by
    unfold keep sector
    erw [pickEq]
    rfl
  have rotatedEq (b : Bool) : rotated (row σ) G target b = rotated (row τ) G target b := by
    unfold rotated selected sector
    erw [pickEq,initEq]
    rfl
  have sameK (path : Path (C.output * G.workspace)) :
      physicalKraus (row σ) G target path = physicalKraus (row τ) G target path := by
    rcases path with _ | (_ | ⟨b,_ | j⟩)
    · simp only [physicalKraus,verify]
      erw [acceptEq]
      rfl
    · simp only [physicalKraus,all]
      erw [acceptEq,initEq]
      rfl
    · simp only [physicalKraus]
      erw [keepEq b,rotatedEq b]
      rfl
    · simp only [physicalKraus]
      erw [keepEq b,rotatedEq b]
      rfl
  have sameRead : readCoordinate (row σ) G target = readCoordinate (row τ) G target := by
    unfold readCoordinate
    congr 1
    funext k
    exact sameK ((Fintype.equivFin (Path (C.output * G.workspace))).symm k)
  change rowCode (row σ) G positive a (C.prepare t c) blank = rowCode (row τ) G positive a (C.prepare t c) blank
  unfold rowCode
  dsimp only
  erw [targetEq,sameRead]
  congr 1

private theorem parse_header_missing (p : TestPosition I f C R n) (normal : (A (I := I) (f := f)).normal n = true)
    (header : ((A (I := I) (f := f)).setup n).parseHeader (r₁ := (A (I := I) (f := f)).firstRounds n)
      ((A (I := I) (f := f)).copies.readCopy n p.transcript i) = none) :
    V19SenderCollision.parse (A (I := I) (f := f)) R C n i p = none := by
  simp only [V19SenderCollision.parse,dite_eq_left normal]
  split
  · rfl
  · rename_i head h
    rw [header] at h
    contradiction

private theorem parse_header_cases (p : TestPosition I f C R n)
    (normal : (A (I := I) (f := f)).normal n = true)
    (head : CopySetup.Header ((A (I := I) (f := f)).inputPred n) ((A (I := I) (f := f)).setup n).keyWidth)
    (header : ((A (I := I) (f := f)).setup n).parseHeader (r₁ := (A (I := I) (f := f)).firstRounds n)
      ((A (I := I) (f := f)).copies.readCopy n p.transcript i) = some head) :
    let result := V19SenderCollision.parse (A (I := I) (f := f)) R C n i p
    (¬head.second = false → result = none) ∧
    (head.second = false →
      ((A (I := I) (f := f)).setup n).recordedBranch1Mask (r₁ := (A (I := I) (f := f)).firstRounds n)
        ((A (I := I) (f := f)).copies.readCopy n p.transcript i) = none → result = none) ∧
    (∀ (first : head.second = false) seed mask
      (packet : ((A (I := I) (f := f)).setup n).recordedBranch1Mask (r₁ := (A (I := I) (f := f)).firstRounds n)
        ((A (I := I) (f := f)).copies.readCopy n p.transcript i) = some (seed,mask)),
      result = some ⟨p.transcript,fun _ => rfl,normal,head,header,first,seed,mask,packet⟩) := by
  simp only [V19SenderCollision.parse,dite_eq_left normal]
  split
  · rename_i h
    rw [header] at h
    contradiction
  · rename_i got h
    have same := Option.some.inj (h.symm.trans header)
    subst got
    refine ⟨?_,?_ ,?_⟩
    · intro reject
      simp only [dite_eq_right reject]
    · intro first missing
      simp only [dite_eq_left first]
      split
      · rfl
      · rename_i seed mask packet
        rw [missing] at packet
        contradiction
    · intro first seed mask packet
      simp only [dite_eq_left first]
      split
      · rename_i missing
        rw [missing] at packet
        contradiction
      · rename_i seed' mask' found
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (packet.symm.trans found))
        rfl

/-- Compile exactly the native targeted first-branch terminal operation.
The preparatory metadata are classical and the instrument consumes the
real post-key quantum register at run time. -/
def terminalCode (blank : Fin C.memory) : V19UniformCollisionBackend.Terminal I f C n :=
  fun tape a entry t c =>
    let p : Position C (P (I := I) (f := f) (R := R)) n := ⟨tape,t,c,C.initial⟩
    match V19SenderCollision.parse (A (I := I) (f := f)) R C n i p with
    | none => Program.pure none _
    | some row =>
      if entry = some a ∧ F.targetHashGame.hash n (V19RecordedCollision.tapeKey I f n i tape) a = row.head.hash then
        let G := V19InstrumentReflection.ofUnitary C _ n p negate (L.implement t c) (L.initialized t c)
        rowCode row G.gates positive a (C.prepare t c) blank
      else Program.pure none _

set_option maxHeartbeats 2600000 in
theorem terminal_law (blank : Fin C.memory) (tape : Tape (A (I := I) (f := f)) n)
    (a : Bits (F.width n)) (entry : Option (Bits (F.width n))) (t : Transcript) (c : C.Control) (s : State C.memory) :
    ((terminalCode I f C R n i L negate positive blank tape a entry t c).run s).map Prod.fst =
      V19RecordedCollision.candidate I f C R n i L negate positive a entry tape (some ⟨tape,t,c,s⟩) := by
  unfold terminalCode V19RecordedCollision.candidate
  dsimp only
  let p : TestPosition I f C R n := ⟨tape,t,c,s⟩
  let q : TestPosition I f C R n := ⟨tape,t,c,C.initial⟩
  by_cases normal : (A (I := I) (f := f)).normal n = true
  · cases h : ((A (I := I) (f := f)).setup n).parseHeader (r₁ := (A (I := I) (f := f)).firstRounds n)
      ((A (I := I) (f := f)).copies.readCopy n t i) with
    | none =>
      conv_lhs => rw [parse_header_missing I f C R n i q normal h]
      conv_rhs => rw [parse_header_missing I f C R n i p normal h]
      simp only [Program.run_pure,PMF.pure_map]
    | some head =>
      have qparse := parse_header_cases I f C R n i q normal head h
      have pparse := parse_header_cases I f C R n i p normal head h
      by_cases first : head.second = false
      · cases hx : ((A (I := I) (f := f)).setup n).recordedBranch1Mask (r₁ := (A (I := I) (f := f)).firstRounds n)
          ((A (I := I) (f := f)).copies.readCopy n t i) with
        | none =>
            conv_lhs => rw [qparse.2.1 first hx]
            conv_rhs => rw [pparse.2.1 first hx]
            simp only [Program.run_pure,PMF.pure_map]
        | some packet =>
            rcases packet with ⟨seed,mask⟩
            conv_lhs => rw [qparse.2.2 first seed mask hx]
            conv_rhs => rw [pparse.2.2 first seed mask hx]
            dsimp only
            by_cases matchEntry : entry = some a ∧
                F.targetHashGame.hash n (V19RecordedCollision.tapeKey I f n i tape) a = head.hash
            · simp only [ite_eq_left matchEntry]
              let row : V19OpeningReadout.Row (A (I := I) (f := f)) R n i (localTest C _ n p) :=
                ⟨t,fun _ => rfl,normal,head,h,first,seed,mask,hx⟩
              let G := V19InstrumentReflection.ofUnitary C _ n p negate (L.implement t c) (L.initialized t c)
              change ((parsedCode I f C R n i L negate positive tape t c C.initial normal head h first seed mask hx a blank).run s).map
                Prod.fst = response row G.gates positive a
              rw [parsedCode_state I f C R n i L negate positive tape t c C.initial s normal head h first seed mask hx a blank]
              exact row_run row G.gates positive a (C.prepare t c) s rfl blank
            · simp only [ite_eq_right matchEntry,Program.run_pure,PMF.pure_map]
      · conv_lhs => rw [qparse.1 first]
        conv_rhs => rw [pparse.1 first]
        simp only [Program.run_pure,PMF.pure_map]
  · simp only [V19SenderCollision.parse,dite_eq_right normal,Program.run_pure,PMF.pure_map]

end Native

end
end OwfCommit.V19UniformCollisionReadout
