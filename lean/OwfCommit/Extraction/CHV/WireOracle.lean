import OwfCommit.Extraction.CHV.SourceInput

/-! The selected IH sender uses the native controlled send instruments at
both exchanges of each pivot. Every quantum history remains available for
coherent dilation, with abort routed by the original public guard. -/
namespace OwfCommit.CHVWireOracle

open ClassicalInteraction NativeSenderOpening ProverInstruments HeavyParentInstrument
open NativeIHSource InteractiveHashing CausalIH
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.CHVSourceInput.reportMap OwfCommit.CHVSourceInput.run_reportMap
  OwfCommit.CHVSourceInput.run_continue from OwfCommit.Extraction.CHV.SourceInput
open private OwfCommit.CausalIH.singleton from OwfCommit.Binding.CausalIH

variable (C : Circuit) (live : Transcript → Bool)

abbrev Coordinate := Transcript × C.Control

/-- Attach the posterior to the same classical report from the instrument. -/
def attach {Y : Type} (z : Option (Y × Coordinate C) × State C.memory) :
    Option (Y × WireState C) :=
  z.1.map fun (v,t,c) => (v,t,c,z.2)

/-- On a fixed receiver message, use the sender action at its current
transcript and control, checking both ends of the recorded exchange. -/
def exchange (j : ℕ) (q : Coordinate C) (word : Message) (shape : Message → Bool) :
    Program (Option (Message × Coordinate C)) C.memory :=
  OwfCommit.CHVSourceInput.reportMap (Program.send (C.send j q.1 q.2)) fun p =>
    p.bind fun (m,c) =>
      let t := q.1 ++ [(m,word)]
      if shape m && live t then some (m,t,c) else none

theorem exchange_law (j : ℕ) (q : Coordinate C) (ρ : State C.memory)
    (word : Message) (shape : Message → Bool) :
    ((exchange C live j q word shape).run ρ).map (attach C) =
      wireExchange C live j (q.1,q.2,ρ) word shape := by
  rw [exchange,OwfCommit.CHVSourceInput.run_reportMap,wireExchange,← Program.run_send,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext out
  rcases out with ⟨_ | ⟨m,c⟩,σ⟩
  · rfl
  · simp [attach]

/-- Implement the two physical sends of one IH pivot. A failed prompt
terminates without calling the acknowledgment branch. -/
def pivot (j : ℕ) (q : Coordinate C) (row : Message) :
    Program (Option (Message × Coordinate C)) C.memory :=
  (exchange C live j q row List.isEmpty).continueWith fun prompt =>
    match prompt with
    | none => Program.pure none C.memory
    | some (_,mid) => exchange C live (j+1) mid [] OwfCommit.CausalIH.singleton

theorem pivot_law (j : ℕ) (q : Coordinate C) (ρ : State C.memory) (row : Message) :
    ((pivot C live j q row).run ρ).map (attach C) = wirePivot C live j (q.1,q.2,ρ) row := by
  rw [pivot,OwfCommit.CHVSourceInput.run_continue,wirePivot,← exchange_law,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | ⟨_,mid⟩,σ⟩
  · simp [PMF.pure_map,attach]
  · exact exchange_law C live (j+1) mid σ [] OwfCommit.CausalIH.singleton

/-- The external oracle's row is arbitrary. Its native grammar, including
the checks on the receiver word, decides whether the report is live. -/
abbrev reply (offset pos : ℕ) (q : Coordinate C) (row : Message) :=
  pivot C live (offset+2*pos) q row

theorem reply_law (offset pos : ℕ) (q : Coordinate C) (ρ : State C.memory) (row : Message) :
    ((reply C live offset pos q row).run ρ).map (attach C) =
      (wireSender C live offset).reply pos (q.1,q.2,ρ) row :=
  pivot_law C live (offset+2*pos) q ρ row

private def bitReport : Option (Message × Coordinate C) → Option (Bool × Coordinate C)
  | some ([b],q) => some (b,q)
  | _ => none

def bit (offset pos : ℕ) (q : Coordinate C) (row : Message) :
    Program (Option (Bool × Coordinate C)) C.memory :=
  OwfCommit.CHVSourceInput.reportMap (reply C live offset pos q row) (bitReport C)

theorem bit_law (offset pos : ℕ) (q : Coordinate C) (ρ : State C.memory) (row : Message) :
    ((bit C live offset pos q row).run ρ).map (attach C) =
      (wireSender C live offset).bit pos (q.1,q.2,ρ) row := by
  rw [bit,OwfCommit.CHVSourceInput.run_reportMap,Sender.bit,← reply_law,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext out
  rcases out with ⟨_ | ⟨_ | ⟨b,_ | ⟨_,_⟩⟩,_⟩,_⟩ <;> rfl

/-- Draw each honest triangular suffix at its pivot. The encoded row and
the corresponding response remain attached to the terminal sender state. -/
def honest (offset : ℕ) : (m k pos : ℕ) → Coordinate C →
    Program (Option (PublicTranscript m k × Coordinate C)) C.memory
  | 0, _, _, q => Program.pure (some ((),q)) C.memory
  | m+1, k, pos, q => (Program.draw (PMF.uniformOfFintype (Bits (k+m))) C.memory).continueWith fun row =>
    (bit C live offset pos q (encodeRow pos row)).continueWith fun out =>
      match out with
      | none => Program.pure none C.memory
      | some (b,q') => OwfCommit.CHVSourceInput.reportMap (honest offset m k (pos+1) q')
          (Option.map fun (τ,r) => (((row,b),τ),r))

theorem honest_law (offset m k pos : ℕ) (q : Coordinate C) (ρ : State C.memory) :
    ((honest C live offset m k pos q).run ρ).map (attach C) =
      (wireSender C live offset).run m k pos (q.1,q.2,ρ) := by
  induction m generalizing pos q ρ with
  | zero =>
    rw [honest,Program.run_pure,PMF.pure_map,Sender.run]
    rfl
  | succ m ih =>
    rw [honest,Sender.run,OwfCommit.CHVSourceInput.run_continue,Program.run_draw,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext row
    change ((Program.continueWith (bit C live offset pos q (encodeRow pos row)) _).run ρ).map
      (attach C) = ((wireSender C live offset).bit pos (q.1,q.2,ρ) (encodeRow pos row)).bind _
    rw [OwfCommit.CHVSourceInput.run_continue,← bit_law,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with ⟨_ | ⟨b,q'⟩,σ⟩
    · simp [PMF.pure_map,attach]
    · let encode : Option (PublicTranscript m k × Coordinate C) →
          Option (PublicTranscript (m+1) k × Coordinate C) :=
        Option.map (fun (τ,r) => (((row,b),τ),r))
      change ((OwfCommit.CHVSourceInput.reportMap (honest C live offset m k (pos+1) q') encode).run σ).map
        (attach C) =
        ((wireSender C live offset).run m k (pos+1) (q'.1,q'.2,σ)).map
          (Option.map fun p => (((row,b),p.1),p.2))
      refine (OwfCommit.CHVSourceInput.run_reportMap _ encode σ (attach C)).trans ?_
      rw [← ih,PMF.map_comp]
      apply congrArg (PMF.map · _)
      funext x
      rcases x with ⟨_ | ⟨_,_⟩,_⟩ <;> rfl

open Matrix RewindCircuit
open scoped ComplexOrder

/-- The initialized forward columns are the coherent Kraus paths of the
actual two-exchange oracle. All recorded failure paths remain present. -/
theorem reply_initialized (offset pos : ℕ) (q : Coordinate C) (row : Message) :
    let J := (reply C live offset pos q row).instrument
    (InstrumentDilation.unitary J : Operator (C.memory * InstrumentDilation.workspace J)) *
      InstrumentDilation.zeroEmbedding C.memory (InstrumentDilation.blank J) = InstrumentDilation.embed J :=
  InstrumentDilation.unitary_initialized _

/-- The oracle's branch on an arbitrary entangled reference is recovered
by tracing out only its Kraus index. -/
theorem reply_branch (offset pos : ℕ) (q : Coordinate C) (row : Message) {r : ℕ}
    (σ : JointOperator C.memory r) (o : (reply C live offset pos q row).Path) :
    let J := (reply C live offset pos q row).instrument
    InstrumentDilation.recover J o (InstrumentDilation.apply J σ) = J.branch o σ :=
  InstrumentDilation.recover_apply _ _ _

section Native

open PublicHashKey OperationalPooledCHV PrivateStopping GuardedJobIH
open CHVSourceInput (RowData selectedProgram restoreChoice)
open private OwfCommit.OperationalPooledCHV.copyAt from OwfCommit.Extraction.CHV.OperationalPooledCHV
open private OwfCommit.OperationalPooledCHV.contextCut from OwfCommit.Extraction.CHV.OperationalPooledCHV
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.SelectedSourceIH.rowSender OwfCommit.SelectedSourceIH.rowSender_run
  from OwfCommit.Extraction.SelectedSourceIH
open private OwfCommit.CHVSourceInput.drawRow from OwfCommit.Extraction.CHV.SourceInput
set_option quotPrecheck false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))

local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit
local notation "i" => (OwfCommit.OperationalPooledCHV.copyAt I f n c j)
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f N₀ n normal
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)

private abbrev Pick := Choice (Q).T (ProtectedMiss.sitesAt I f n) (Q).padded
local notation "valid₀" => ((ExchangeGrammar.rule I.wire f).valid n)

/-- The selected choice fixes the real wire clock, before seeing the query. -/
abbrev selectedOffset (pick : Pick X) :=
  SelectedSourceIH.jobClock I.wire f n i ((SelectedSourceIH.jobs I.wire f n normal i).take pick.site.val)

variable {contexts : ℕ} (context : PMF (Fin contexts)) (θ : Fin contexts) (pick : Pick X)

/-- The native selected source's next-message circuit on an arbitrary row. -/
abbrev selectedReply (pos : ℕ) (q : Coordinate N₀) (row : Message) :=
  reply N₀ valid₀ (selectedOffset X c j pick) pos q row

theorem selected_reply_law (pos : ℕ) (p : Row D₀) (row : Message) :
    ((selectedReply X c j pick pos (p.transcript,p.control) row).run p.state).map
      (fun z => (attach N₀ z).map (fun (word,s) => (word,putMemory D₀ p.memory s))) =
      ((OperationalPooledCHV.program X c j context).sender θ pick).reply pos p row := by
  let addMemory : Option (Message × WireState N₀) → Option (Message × Row D₀) :=
    Option.map (fun (word,s) => (word,putMemory D₀ p.memory s))
  change ((selectedReply X c j pick pos (p.transcript,p.control) row).run p.state).map
    (addMemory ∘ attach N₀) = _
  rw [← PMF.map_comp,reply_law]
  rfl

theorem selected_honest_law (m k pos : ℕ) (p : Row D₀) :
    ((honest N₀ valid₀ (selectedOffset X c j pick) m k pos (p.transcript,p.control)).run p.state).map
      (fun z => (attach N₀ z).map (fun (τ,s) => (τ,putMemory D₀ p.memory s))) =
      ((OperationalPooledCHV.program X c j context).sender θ pick).run m k pos p := by
  let addMemory : Option (PublicTranscript m k × WireState N₀) →
      Option (PublicTranscript m k × Row D₀) :=
    Option.map (fun (τ,s) => (τ,putMemory D₀ p.memory s))
  change ((honest N₀ valid₀ (selectedOffset X c j pick) m k pos (p.transcript,p.control)).run p.state).map
    (addMemory ∘ attach N₀) = _
  rw [← PMF.map_comp,honest_law]
  exact (OwfCommit.SelectedSourceIH.rowSender_run I f N₀ n normal (Q).ops (Q).initial
    (Q).base c (W := (Q).W) (selectedOffset X c j pick) m k pos p).symm

private def startHonest (m k : ℕ) :
    Option (Pick X × Option (RowData D₀)) →
      Program (Option (Pick X × PublicTranscript m k × RowData D₀)) (N₀).memory
  | some (choice,some (t,ctrl,memory)) =>
    OwfCommit.CHVSourceInput.reportMap
      (honest N₀ valid₀ (selectedOffset X c j choice) m k 0 (t,ctrl))
      (Option.map fun (τ,t',ctrl') => (choice,τ,t',ctrl',memory))
  | _ => Program.pure none (N₀).memory

/-- Run the physical selected preparation and then the selected honest
IH response circuit on the same register. -/
def afterPreparation (m k : ℕ) :=
  (selectedProgram X c j).continueWith (startHonest X c j m k)

private def tagResult {m k : ℕ} (z : Option (Pick X × PublicTranscript m k × RowData D₀) × State (N₀).memory) :
    Option ((Fin contexts × Pick X) × (PublicTranscript m k × Row D₀)) :=
  z.1.map fun (pick,τ,t,ctrl,memory) => ((θ,pick),τ,⟨t,ctrl,z.2,memory⟩)

local notation "P₀" => (OperationalPooledCHV.program X c j context)

/-- The actual prepared row, chosen site and public IH transcript have
their original joint law, including every abort. -/
theorem afterPreparation_law (m k : ℕ) :
    ((afterPreparation X c j m k).run (N₀).initial).map (tagResult X c θ) =
      ((P₀).beforeIHAt θ).bind (fun
        | none => PMF.pure none
        | some (ctrl,p) => (((P₀).sender ctrl.1 ctrl.2).run m k 0 p).map (Option.map (ctrl, ·))) := by
  rw [afterPreparation,OwfCommit.CHVSourceInput.run_continue,← CHVSourceInput.selected_run,
    PMF.map_comp,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext z
  rcases z with ⟨_ | ⟨choice,_ | ⟨t,ctrl,memory⟩⟩,ρ⟩
  · simp [startHonest,tagResult,PMF.pure_map,CHVSourceInput.restoreChoice,OwfCommit.CHVSourceInput.drawRow]
  · simp [startHonest,tagResult,PMF.pure_map,CHVSourceInput.restoreChoice,OwfCommit.CHVSourceInput.drawRow,
      CHVSourceInput.restore]
  · let p : Row D₀ := ⟨t,ctrl,ρ,memory⟩
    change ((OwfCommit.CHVSourceInput.reportMap _ _).run ρ).map (tagResult X c θ) =
      (((P₀).sender θ choice).run m k 0 p).map (Option.map ((θ,choice), ·))
    rw [OwfCommit.CHVSourceInput.run_reportMap,← selected_honest_law X c j context θ choice m k 0 p,PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext q
    rcases q with ⟨_ | ⟨_,_,_⟩,_⟩ <;> rfl

local notation "cut₀" => (OwfCommit.OperationalPooledCHV.contextCut (normal := normal) c j)
local notation "fit₀" => ((ProtocolGrid.normal_iff I.wire f n).mp normal)
local notation "node₀" => (TreeSourceExtraction.source (d := d n) cut₀ fit₀ θ)
private abbrev SourceTranscript (d n : ℕ) :=
  PublicTranscript (TreeSourceExtraction.pivots n d) (ThresholdParameters.output n 0)

/-- The original program resumes only the source jobs after the selected
IH conversation, at the clock reached by its final acknowledgment. -/
abbrev completeProgram (q : Coordinate N₀) :=
  HeavyParentInstrument.jobs (C := N₀) (ExchangeGrammar.rule I.wire f) n
    ((SelectedSourceIH.jobs I.wire f n normal i).drop (pick.site.val+1))
    (selectedOffset X c j pick + (node₀).rounds) (some q)

/-- Decode the actual completed row using the selected public IH transcript. -/
abbrev ready (τ : SourceTranscript (d n) n) (p : Row D₀) :=
  SelectedSourceIH.nativeReady I f N₀ n normal (Q).ops (Q).initial (Q).base c i
    cut₀ context (TreeSourceExtraction.fingerprints (d n) b) (Equiv.refl _) θ
    (W := (Q).W) rfl rfl rfl pick.site τ p

theorem ready_state (τ : SourceTranscript (d n) n) (p : Row D₀) :
    (ready X c j context θ pick τ p).start.state = p.state := rfl

/-- Completion keeps both the physical posterior and the earliest source
transcript used to verify the subsequent first and second openings. -/
theorem complete_law (τ : SourceTranscript (d n) n) (p : Row D₀) :
    ((completeProgram X c j θ pick (p.transcript,p.control)).run p.state).map
      (fun z => (HeavyParentInstrument.restore D₀ p.memory z).map (ready X c j context θ pick τ)) =
      (P₀).complete θ pick τ p := by
  change ((completeProgram X c j θ pick (p.transcript,p.control)).run p.state).map
    (Option.map (ready X c j context θ pick τ) ∘ HeavyParentInstrument.restore D₀ p.memory) = _
  rw [← PMF.map_comp, HeavyParentInstrument.jobs_law]
  rfl

end Native

end
end OwfCommit.CHVWireOracle
