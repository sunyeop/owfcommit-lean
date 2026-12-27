import OwfCommit.Extraction.CHV.PivotColumns

/-! Instantiation of the chronological Kraus columns for the native prompt
and acknowledgement, for every input column of the sender's private memory. -/
namespace OwfCommit.CHVPivotColumnsNative

open ClassicalInteraction InteractiveHashing Matrix NativeSenderOpening ProverInstruments RewindCircuit
open HeavyParentInstrument CHVWireOracle CHVPivotColumns
open scoped Classical ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.CausalIH.singleton from OwfCommit.Binding.CausalIH
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open private OwfCommit.InstrumentComposition.amplitude from OwfCommit.Quantum.InstrumentComposition

variable (C : Circuit) (live : Transcript → Bool) (j : ℕ) (q : Coordinate C) (row : Message)

abbrev prompt := exchange C live j q row List.isEmpty

def next (report : Option (Message × Coordinate C)) : Program (Option (Message × Coordinate C)) C.memory :=
  match report with
  | none => Program.pure none C.memory
  | some (_,mid) => exchange C live (j+1) mid [] OwfCommit.CausalIH.singleton

abbrev ack := fun a : (prompt C live j q row).Path =>
  next C live j ((prompt C live j q row).report a)

abbrev Pivot := pivot C live j q row

private abbrev First := (prompt C live j q row).instrument
private abbrev Rest (a : (prompt C live j q row).Path) := (ack C live j q row a).instrument
private abbrev Complete := (Pivot C live j q row).instrument

abbrev Record := InstrumentDilation.Record (Complete C live j q row)
abbrev Chronological :=
  Σ z : (Pivot C live j q row).Path, Fine (First C live j q row) (Rest C live j q row) z

def decodeRecord : Record C live j q row → Option (Chronological C live j q row)
  | none => none
  | some ⟨z,k⟩ =>
    (decodeFine (First C live j q row) (Rest C live j q row) z k).map (Sigma.mk z)

/-- Insert the two actual outcome indices into the existing continuation
register. The reserved blank and the zero Kraus columns are skipped. -/
def recordEmbedding : Chronological C live j q row ↪ Record C live j q row where
  toFun p := some ⟨p.1,encodeFine (First C live j q row) (Rest C live j q row) p.1 p.2⟩
  inj' := fun p r same => by
    have d := congrArg (decodeRecord C live j q row) same
    simpa [decodeRecord] using d

@[simp] theorem decode_recordEmbedding (p : Chronological C live j q row) :
    decodeRecord C live j q row (recordEmbedding C live j q row p) = some p := by
  change (decodeFine (First C live j q row) (Rest C live j q row) p.1
    (encodeFine (First C live j q row) (Rest C live j q row) p.1 p.2)).map (Sigma.mk p.1) = some p
  rw [decode_encodeFine]
  rfl

theorem recordEmbedding_decode (r : Record C live j q row) (p : Chronological C live j q row)
    (h : decodeRecord C live j q row r = some p) : recordEmbedding C live j q row p = r := by
  rcases r with _ | ⟨z,k⟩
  · cases h
  · cases found : decodeFine (First C live j q row) (Rest C live j q row) z k with
    | none =>
      simp [decodeRecord,found] at h
    | some a =>
      have equal : (⟨z,a⟩ : Chronological C live j q row) = p := by
        simpa only [decodeRecord,found,Option.map_some,Option.some.injEq] using h
      subst p
      change (some ⟨z, encodeFine _ _ z a⟩ : Record C live j q row) = some ⟨z,k⟩
      rw [encode_of_decodeFine _ _ z k a found]

theorem prompt_kraus (a : (prompt C live j q row).Path)
    (i : Fin ((First C live j q row).rank a)) :
    (First C live j q row).kraus a i = (C.send j q.1 q.2).instrument.kraus a i := rfl

/-- The abort continuation emits no second outcome and acts by the
identity. A live continuation uses the second registered send's exact
Kraus operator even when that send subsequently reports failure. -/
def nextOperator : (report : Option (Message × Coordinate C)) →
    (b : (next C live j report).Path) → Fin ((next C live j report).instrument.rank b) → Operator C.memory
  | none, _, _ => 1
  | some (_,mid), b, i => (C.send (j+1) mid.1 mid.2).instrument.kraus b i

theorem next_kraus (report : Option (Message × Coordinate C)) (b : (next C live j report).Path)
    (i : Fin ((next C live j report).instrument.rank b)) :
    (next C live j report).instrument.kraus b i = nextOperator C live j report b i := by
  rcases report with _ | ⟨_,mid⟩
  · cases b
    change OwfCommit.InstrumentComposition.amplitude ((PMF.pure ()) ()).toReal • 1 = (1 : Operator C.memory)
    simp [OwfCommit.InstrumentComposition.amplitude,PMF.pure_apply]
  · rfl

def chronologicalOperator (p : Chronological C live j q row) : Operator C.memory :=
  nextOperator C live j ((prompt C live j q row).report p.1.1) p.1.2 p.2.2 *
    (C.send j q.1 q.2).instrument.kraus p.1.1 p.2.1

/-- The full initialized column uses only the chronological outcomes.
A target outside their decoded support has amplitude zero. -/
theorem initialized_entry (a i : Fin C.memory) (r : Record C live j q row) :
    InstrumentDilation.embed (Complete C live j q row)
      (InstrumentDilation.coordinate (Complete C live j q row) (a,r)) i =
        match decodeRecord C live j q row r with
        | none => 0
        | some p => chronologicalOperator C live j q row p a i := by
  rw [InstrumentDilation.embed_coordinate]
  rcases r with _ | ⟨z,k⟩
  · rfl
  · change (keepDependent (First C live j q row) (Rest C live j q row)).kraus z k a i = _
    rw [keepDependent_kraus]
    cases fine : decodeFine (First C live j q row) (Rest C live j q row) z k with
    | none => simp [decodeRecord,fine]
    | some p =>
      simp only [decodeRecord,fine,Option.map_some,chronologicalOperator]
      rw [next_kraus,prompt_kraus]

theorem embedded_entry (a i : Fin C.memory) (p : Chronological C live j q row) :
    InstrumentDilation.embed (Complete C live j q row)
      (InstrumentDilation.coordinate (Complete C live j q row) (a,recordEmbedding C live j q row p)) i =
        chronologicalOperator C live j q row p a i := by
  rw [initialized_entry,decode_recordEmbedding]

end
end OwfCommit.CHVPivotColumnsNative
