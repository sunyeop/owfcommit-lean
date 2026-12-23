import V19CHVSetupBound

/-! One finite terminal measurement emits the original raw report. Its
classical event tests recover the joined terminal effects. -/
namespace OwfCommit.V19CHVJointOutput

open ClassicalInteraction InteractiveHashing Matrix NativeSenderOpening SourceRootReadout
open V19CHVBlockwise V19HeavyParentInstrument V19CHVTerminalTrace
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

open private OwfCommit.V19CHVLeafScore.branchOperator_effect from V19CHVLeafScore
open private OwfCommit.SourceRootReadout.trace_unitReference from SourceRootReadout

/-- The finite measurement label can retain hidden paths even when the
type of its raw reports has no finite enumeration. -/
structure Measurement (R : Type) (d : ℕ) where
  Outcome : Type
  outcomeFintype : Fintype Outcome
  report : Outcome → R
  effect : Outcome → Operator d
  positive : ∀ o, (effect o).PosSemidef
  complete : ∑ o, effect o = 1

attribute [instance] Measurement.outcomeFintype

namespace Measurement

variable {R : Type} {d : ℕ}

def coarse (M : Measurement R d) (accept : R → Bool) : Operator d :=
  ∑ o, if accept (M.report o) then M.effect o else 0

def fromProgram (P : Program R d) : Measurement R d where
  Outcome := P.Path
  outcomeFintype := inferInstance
  report := P.report
  effect o := ∑ k, (P.instrument.kraus o k)ᴴ * P.instrument.kraus o k
  positive o := Matrix.posSemidef_sum _ fun k _ =>
    Matrix.posSemidef_conjTranspose_mul_self (P.instrument.kraus o k)
  complete := P.instrument.complete

private theorem fromProgram_trace (P : Program R d) (o : P.Path) (ρ : Operator d) :
    ((fromProgram P).effect o * ρ).trace = (branchOperator P.instrument o ρ).trace := by
  simp only [fromProgram,branchOperator,Matrix.sum_mul,Matrix.trace_sum]
  exact Finset.sum_congr rfl fun _ _ => (Matrix.trace_mul_cycle _ _ _).symm

theorem coarse_fromProgram (P : Program R d) (accept : R → Bool) :
    (fromProgram P).coarse accept = readEffect (readGood P accept) true := by
  ext i j : 1
  let ρ : Operator d := Matrix.single j i 1
  have read := trace_readGood P accept true (unitReference ρ)
  simp only [unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference,
    OwfCommit.V19CHVLeafScore.branchOperator_effect] at read
  have score : (((fromProgram P).coarse accept) * ρ).trace =
      (readEffect (readGood P accept) true * ρ).trace := by
    rw [coarse,Matrix.sum_mul,Matrix.trace_sum,read]
    apply Finset.sum_congr rfl
    intro t _
    change ((if accept (P.report t) then (fromProgram P).effect t else 0) * ρ).trace = _
    cases accept (P.report t)
    · simp
    · simpa using fromProgram_trace P t ρ
  simpa [ρ,Matrix.trace_mul_single] using score

section Sectors

variable {S : Type} [Fintype S] [DecidableEq S] {dim : S → ℕ} {total : ℕ}
  (layout : Fin total ≃ Σ s, Fin (dim s)) (localRead : ∀ s, Measurement R (dim s))

private def atSector (s : S) (E : Operator (dim s)) (t : S) : Operator (dim t) :=
  if same : s = t then same ▸ E else 0

private theorem sum_sectors (E : ∀ s, (localRead s).Outcome → Operator (dim s)) (t : S) :
    (∑ o : Σ s, (localRead s).Outcome, atSector o.1 (E o.1 o.2) t) = ∑ o, E t o := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · simp [atSector]
  · intro s _ different
    simp [atSector,different]

/-- Read the sector and then its local measurement, preserving the
effects on each block of the common register. -/
def directSum : Measurement R total where
  Outcome := Σ s, (localRead s).Outcome
  outcomeFintype := inferInstance
  report o := (localRead o.1).report o.2
  effect o := join layout (atSector o.1 ((localRead o.1).effect o.2))
  positive o := by
    apply join_psd
    intro t
    by_cases same : o.1 = t
    · subst t
      simpa [atSector] using (localRead o.1).positive o.2
    · simpa [atSector,same] using (Matrix.PosSemidef.zero : (0 : Operator (dim t)).PosSemidef)
  complete := by
    rw [← join_sum,← join_one layout]
    apply congrArg (join layout)
    funext t
    exact (sum_sectors localRead (fun s => (localRead s).effect) t).trans (localRead t).complete

theorem coarse_directSum (accept : R → Bool) :
    (directSum layout localRead).coarse accept = join layout (fun s => (localRead s).coarse accept) := by
  change (∑ o : Σ s, (localRead s).Outcome,
    if accept ((localRead o.1).report o.2) then join layout (atSector o.1 ((localRead o.1).effect o.2))
    else 0) = _
  have step (o : Σ s, (localRead s).Outcome) :
      (if accept ((localRead o.1).report o.2) then join layout (atSector o.1 ((localRead o.1).effect o.2)) else 0) =
        join layout (atSector o.1
          (if accept ((localRead o.1).report o.2) then (localRead o.1).effect o.2 else 0)) := by
    cases accept ((localRead o.1).report o.2)
    · have zeros : atSector o.1 (0 : Operator (dim o.1)) = fun _ => 0 := by
        funext t
        by_cases same : o.1 = t
        · subst t
          simp [atSector]
        · simp [atSector,same]
      simp [zeros]
    · simp
  simp only [step,← join_sum]
  apply congrArg (join layout)
  funext t
  exact sum_sectors localRead (fun s o => if accept ((localRead s).report o) then (localRead s).effect o else 0) t

end Sectors
end Measurement

section Selected

open V19PublicKey V19OperationalPooledCHV V19CHVPrefixExecution V19CHVGlobalPadding
open V19CHVSetupBound V19CHVPhysicalTarget
open private OwfCommit.V19CHVOutputOracle.Memory OwfCommit.V19CHVOutputOracle.Report from V19CHVOutputOracle
open private OwfCommit.V19CHVPaddedRead.coords OwfCommit.V19CHVPaddedRead.represent from V19CHVPaddedRead
open private OwfCommit.V19CHVPhysicalTarget.readout from V19CHVPhysicalTarget
open private OwfCommit.V19CHVSetupBound.LiveSetup OwfCommit.V19CHVSetupBound.dimensionAt
  OwfCommit.V19CHVSetupBound.liveSetup OwfCommit.V19CHVSetupBound.commonLayout
  OwfCommit.V19CHVSetupBound.terminalAt from V19CHVSetupBound

attribute [local instance] nodeFintype
attribute [local irreducible] V19Grid.schedule
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  (cut : Fin (V19SourceExtraction.pivots n (D n)+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "prep" => V19CHVSourceInput.selectedProgram X c j
local notation "d₀" => X.recorder.circuit.memory
local notation "w₀" => V19Parameters.output n 0 + (V19SourceExtraction.pivots n (D n)-cut.val)
local notation "rows₀" => selectedRows X c j
local notation "Raw" => OwfCommit.V19CHVOutputOracle.Report (contexts := contexts) X
local notation "Setup" => OwfCommit.V19CHVSetupBound.LiveSetup X c
local notation "dimAt" => OwfCommit.V19CHVSetupBound.dimensionAt X c j cut
local notation "setupOf" => OwfCommit.V19CHVSetupBound.liveSetup X c j
local notation "layout" => OwfCommit.V19CHVSetupBound.commonLayout X c j cut

private def bankLayout (pick : Pick X) (ctrl : Coord X) :
    Fin (Fintype.card (Global (rows₀ pick) cut.val w₀ 0 ctrl)) ≃
      Σ _ : V19CHVCutTerminal.BankAt X c j pick ctrl cut, Fin d₀ :=
  (OwfCommit.V19CHVPaddedRead.coords (rows₀ pick)).trans
    ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

private theorem join_bankLayout (pick : Pick X) (ctrl : Coord X)
    (E : V19CHVCutTerminal.BankAt X c j pick ctrl cut → Operator d₀) :
    join (bankLayout X c j cut pick ctrl) E =
      OwfCommit.V19CHVPaddedRead.represent (rows₀ pick) (Matrix.blockDiagonal E) := by
  let coords := OwfCommit.V19CHVPaddedRead.coords (rows₀ pick) (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
  ext x y : 1
  change (Matrix.blockDiagonal' E) ⟨(coords x).2,(coords x).1⟩ ⟨(coords y).2,(coords y).1⟩ =
    (Matrix.blockDiagonal E) (coords x) (coords y)
  obtain ⟨i,a⟩ := coords x
  obtain ⟨j,b⟩ := coords y
  rw [Matrix.blockDiagonal_apply']
  by_cases same : a = b
  · subst b
    simp [Matrix.blockDiagonal'_apply_eq]
  · simp [Matrix.blockDiagonal'_apply,same]

private def setupOutput (i : Fin contexts) (H : Transcript) :
    (a : Option Setup) → Measurement (Option Raw) (dimAt a)
  | none => Measurement.fromProgram (Program.pure none d₀)
  | some (pick,ctrl,memory) =>
    Measurement.directSum (bankLayout X c j cut pick ctrl) (fun bank => Measurement.fromProgram
      (pairedOutput X c j context i pick memory (V19CHVCutTerminal.stop X c j pick ctrl cut H bank)))

private theorem setupOutput_coarse (i : Fin contexts) (H : Transcript) (accept : Option Raw → Bool)
    (reject : accept none = false) (a : Option Setup) :
    (setupOutput X c j cut context i H a).coarse accept =
      OwfCommit.V19CHVSetupBound.terminalAt X c j cut context i accept H a := by
  rcases a with _ | ⟨pick,ctrl,memory⟩
  · change (Measurement.fromProgram (Program.pure none d₀)).coarse accept = 0
    simp [Measurement.coarse,Measurement.fromProgram,Program.pure,reject]
  · rw [setupOutput,Measurement.coarse_directSum]
    change join (bankLayout X c j cut pick ctrl) _ =
      OwfCommit.V19CHVPaddedRead.represent (rows₀ pick) (V19CHVHistoryEffect.terminal (rows₀ pick)
        (q := ctrl) (fun out => readEffect (OwfCommit.V19CHVPhysicalTarget.readout X c j context i pick memory
          accept (some ⟨cut,out⟩)) true) H)
    rw [V19CHVHistoryEffect.terminal,← join_bankLayout]
    apply congrArg (join (bankLayout X c j cut pick ctrl))
    funext bank
    cases h : V19CHVStoppedHistory.decode (rows₀ pick) bank H
    · rw [show V19CHVCutTerminal.stop X c j pick ctrl cut H bank = none from by
        simp [V19CHVCutTerminal.stop,h]]
      change (Measurement.fromProgram (Program.pure none d₀)).coarse accept = 0
      simp [Measurement.coarse,Measurement.fromProgram,Program.pure,reject]
    · rw [Measurement.coarse_fromProgram]
      simp [OwfCommit.V19CHVPhysicalTarget.readout,V19CHVCutTerminal.stop,h]

/-- The common sender's terminal measurement depends on the public
context and history, and emits the original paired report or abort. -/
def terminalOutput (i : Fin contexts) (H : Transcript) :=
  Measurement.directSum layout (fun path => setupOutput X c j cut context i H (setupOf path))

theorem terminalOutput_coarse (i : Fin contexts) (H : Transcript) (accept : Option Raw → Bool)
    (reject : accept none = false) :
    (terminalOutput X c j cut context i H).coarse accept =
      join layout (fun path => OwfCommit.V19CHVSetupBound.terminalAt X c j cut context i accept H (setupOf path)) := by
  rw [terminalOutput,Measurement.coarse_directSum]
  exact congrArg (join layout) (funext fun path => setupOutput_coarse X c j cut context i H accept reject (setupOf path))

end Selected
end
end OwfCommit.V19CHVJointOutput
