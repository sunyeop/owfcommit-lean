import OwfCommit.Extraction.NativeIHSource

/-! The selected-IH experiment threads one private state through its
    continuation. The checkpoint operators in the longer trajectory law
    are analysis annotations and need not be produced to read its records. -/
namespace OwfCommit.NativePairReadout

open ClassicalInteraction InteractiveHashing NativeIHSource NativeSourcePair
open SourceStopExecution SourceStopExecution.Recorder
open scoped Classical ENNReal

noncomputable section

section Records

variable {State First Last : Type} {padded : ℕ}

/-- Consume each state in its next transition and keep just the reported
    first and last records. The first record is coarse in the native run. -/
def pairRecords (K : Kernel State First padded) (last : State → Fin padded → PMF Last) (start : State) :
    (T : ℕ) → (Fin T → Fin padded) → Fin T → Fin T → PMF (Option (First × Last))
  | 0, _, i, _ => i.elim0
  | n+1, tape, i, j => Fin.cases (PMF.pure none) (fun k =>
      (K.draw start (tape 0)).bind fun first =>
        let next := K.advance start (tape 0) first
        Fin.cases
          ((K.checkpoint next n (Fin.tail tape) k).bind fun state =>
            (last state (tape k.succ)).map fun last => some (first,last))
          (fun l => pairRecords K last next n (Fin.tail tape) l k) i) j

theorem pairTo_only_records (K : Kernel State First padded) (last : State → Fin padded → PMF Last)
    (start : State) {T : ℕ} (tape : Fin T → Fin padded) (i j : Fin T) :
    (pairTo K last start T tape i j).map (Option.map fun r => (r.first,r.last)) =
      pairRecords K last start T tape i j := by
  induction T generalizing start with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [pairTo, pairRecords, PMF.pure_map]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [pairTo, pairRecords, Fin.cases_succ, Fin.cases_zero, PMF.map_bind, PMF.map_comp]
        rfl
      · simp only [pairTo, pairRecords, Fin.cases_succ, PMF.map_bind]
        congr 1
        funext first
        exact ih (K.advance start (tape 0) first) (Fin.tail tape) i j

end Records

section Sender

variable {Θ State : Type} {u m k T sites padded d estimates seeds indices fingerprints : ℕ}
variable (P : NativeIHSource.Program Θ State u m k T sites padded d estimates seeds indices fingerprints)
variable [Nonempty (Fin seeds)]

abbrev Readouts := NativeIHSource.Program.OpeningPair (Θ := Θ) (m := m) (k := k)
  (indices := indices) (seeds := seeds) (fingerprints := fingerprints) (d := d)

def readReady (control : P.Control) (τ : PublicTranscript m k)
    (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
      (indices := indices) P.format control.1) :
    PMF (Option (Readouts (Θ := Θ) (m := m) (k := k) (indices := indices)
      (seeds := seeds) (fingerprints := fingerprints) (d := d))) :=
  let c := control.2
  let R := B.operationsAt c.site P.index τ
  (pairRecords R.kernel.logged (fun p _ => terminal R p.1) (B.start,[]) T c.schedule
    c.slots.1 c.slots.2).map (Option.map fun (first,last) =>
      ⟨control.1,τ,coarseRecord first,
        (fullOpening R c.site last).map fun o => (o,fingerprintObservation R c.site o.witness)⟩)

theorem readReady_eq (control : P.Control) (τ : PublicTranscript m k)
    (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
      (indices := indices) P.format control.1) :
    (P.pairAfter control τ B).map (Option.map (NativeIHSource.Program.PairSample.openings P)) =
      readReady P control τ B := by
  unfold NativeIHSource.Program.pairAfter readReady
  dsimp only
  rw [← pairTo_only_records, PMF.map_comp, PMF.map_comp]
  congr 1
  funext row
  cases row <;> rfl

/-- The selected-source prefix hands one state to the classical-message
    sender and receives one state back for the recorder continuation. -/
def afterPrefix (prepared : Option (P.Control × State)) :
    PMF (Option (Readouts (Θ := Θ) (m := m) (k := k) (indices := indices)
      (seeds := seeds) (fingerprints := fingerprints) (d := d))) :=
  match prepared with
  | none => PMF.pure none
  | some initial =>
    (P.controlledSender.run m k 0 initial).bind fun
      | none => PMF.pure none
      | some (τ,control,state) =>
        (P.complete control.1 control.2 τ state).bind fun
          | none => PMF.pure none
          | some ready => readReady P control τ ready

theorem afterPrefix_eq (prepared : Option (P.Control × State)) :
    (P.afterPrefix prepared).map (Option.map (NativeIHSource.Program.PairSample.openings P)) =
      afterPrefix P prepared := by
  rcases prepared with _ | ready
  · simp [NativeIHSource.Program.afterPrefix, afterPrefix, PMF.pure_map]
  · simp only [NativeIHSource.Program.afterPrefix, afterPrefix, PMF.map_bind]
    congr 1
    funext receipt
    rcases receipt with _ | ⟨τ,control,state⟩
    · simp [PMF.pure_map]
    · simp only [PMF.map_bind]
      congr 1
      funext ready
      cases ready with
      | none => simp [PMF.pure_map]
      | some run => exact readReady_eq P control τ run

variable [Nonempty (Fin T)] [Nonempty (Fin padded)]

/-- The statically selected pre-IH law is the exact prefix used by the
    two record readout and thus by the external CHV hypothesis. -/
theorem openingLaw (context : PMF Θ) :
    P.openingLaw context = (P.beforeIH context).bind (afterPrefix P) := by
  rw [NativeIHSource.Program.openingLaw, P.joint_through_prefix, PMF.map_bind]
  exact congrArg ((P.beforeIH context).bind) (funext (afterPrefix_eq P))

theorem score_by_prefix (context : PMF Θ) (success : Bool) :
    ((P.openingLaw context).map P.openingScore) success =
      ∑' p, (P.beforeIH context) p * (((afterPrefix P p).map P.openingScore) success) := by
  rw [openingLaw, PMF.map_bind, PMF.bind_apply]

theorem pairMass (context : PMF Θ) :
    P.pairMass context = ((((P.beforeIH context).bind (afterPrefix P)).map P.openingScore) true).toReal := by
  rw [← openingLaw, P.pairMass_openingLaw]

/-- Apply the supplied external CHV inequality to the score of the
    record-only execution on its original pre-IH ensemble. -/
theorem chv_bound (context : PMF Θ) {terminal : SourceTerminalFamily} {C : ℕ+}
    (bound : P.CHV context terminal C) {ε : ℝ} (positive : 0 < ε)
    (pair : ε ≤ ((((P.beforeIH context).bind (afterPrefix P)).map P.openingScore) true).toReal) :
    ε ^ 2 / ((C : ℝ) * (2 : ℝ)^k * ((k+m : ℕ) : ℝ)^2) ≤ terminal.originalMass := by
  exact bound.bound ε positive (by rwa [pairMass P context])

end Sender

end
end OwfCommit.NativePairReadout
