import OwfCommit.Extraction.CHV.CutTerminal
import OwfCommit.Extraction.CHV.HistoryEffect

/-! The actual cut terminal on a fixed bank and the persistence of failed
history decoding under changes to later slots. -/
namespace OwfCommit.CHVLeafScore

open ClassicalInteraction InteractiveHashing Matrix NativeSenderOpening
open CHVGlobalPadding CHVHistoryRouter CHVHistoryAdvance CHVStoppedHistory
open CHVBranchTransport HeavyParentInstrument
open scoped Classical Kronecker
noncomputable section

attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency false

section Decode

open private OwfCommit.CHVStoppedHistory.afterReport OwfCommit.CHVStoppedHistory.afterReport_congr
  from OwfCommit.Extraction.CHV.StoppedHistory
open private OwfCommit.CHVHistoryRouter.rootDepth OwfCommit.CHVHistoryRouter.rootDepth_val
  from OwfCommit.Extraction.CHV.HistoryRouter

variable {Q : Type} {d : ℕ} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "Bank₀" => CHVGlobalPadding.Bank (Slot P r k p q)
local notation "Context₀" => Context P (r := r) (k := k) (p := p) (q := q)
local notation "initial" => (Context.initial P (r := r) (k := k) (p := p) (q := q))

/-- Each proper segment of a complete accepted wire has its own encoded
native walk in the same bank. -/
theorem encoded_prefix (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (path : Complete P (k := k) m pos ctrl) (C : Context₀ m pos ctrl)
    (encoded : path.encoded P bank C) (history suffix : Transcript)
    (wire : encodeFrom pos (path.typed P) = history ++ suffix)
    (proper : history.length < m) :
    ∃ walk : Walk P m k pos ctrl, transcript P walk = history ∧ Encoded P bank C walk := by
  induction path generalizing history with
  | done => omega
  | next m pos ctrl h a b ctrl' ok tail ih =>
    cases history with
    | nil => exact ⟨.here m k pos ctrl,rfl,trivial⟩
    | cons head rest =>
      cases m with
      | zero => simp at proper
      | succ m =>
        have equal : ([b],encodeRow pos h) :: encodeFrom (pos+1) (tail.typed P) =
            head :: (rest ++ suffix) := wire
        injection equal with front back
        obtain ⟨next,written,legal⟩ := ih (C.next P h a ok) encoded.2 rest back (by
          simp only [List.length_cons] at proper
          omega)
        exact ⟨.next (m+1) k pos ctrl h a b ctrl' ok next,
          by simp only [transcript,front,written],⟨encoded.1,legal⟩⟩

theorem route_some_of_decode_append (bank : Bank₀) (history suffix : Transcript)
    (proper : history.length < r) (result : PublicTranscript r k × Q)
    (decoded : decode P bank (history ++ suffix) = some result) :
    ∃ n, route P bank history = some n := by
  obtain ⟨path,legal,wire,_⟩ := (decode_some_iff P bank _ _).mp decoded
  obtain ⟨walk,rfl,encoded⟩ := encoded_prefix P bank path initial legal history suffix wire proper
  exact ⟨visited P walk,route_encoded P bank walk encoded⟩

/-- A proper prefix already rejected by the router still rejects as a
complete wire after any extension that preserves its recorded slots. -/
theorem decode_append_eq_none_of_route_none (bank later : Bank₀) (history suffix : Transcript)
    (proper : history.length < r) (dead : route P bank history = none)
    (same : ∀ i : Fin r, i.val < history.length → later i = bank i) :
    decode P later (history ++ suffix) = none := by
  cases checked : decode P later (history ++ suffix) with
  | none => rfl
  | some result =>
    obtain ⟨n,live⟩ := route_some_of_decode_append P later history suffix proper result checked
    rw [route_past P history later bank same,dead] at live
    contradiction

/-- A failing decoder at the end of an encoded walk forces rejection of
the whole wire, including when the failed exchange was the last row. -/
theorem decodeFrom_eq_none_after_walk (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (walk : Walk P m k pos ctrl) (C : Context₀ m pos ctrl) (encoded : Encoded P bank C walk)
    (suffix : Transcript)
    (dead : CHVStoppedHistory.decodeFrom P bank (remaining P walk) (position P walk)
      (reached P walk) (after P C walk) suffix = none) :
    CHVStoppedHistory.decodeFrom P bank m pos ctrl C (transcript P walk ++ suffix) = none := by
  induction walk with
  | here => exact dead
  | next m k pos ctrl h a b ctrl' ok walk ih =>
    obtain ⟨⟨i,stored⟩,validTail⟩ := encoded
    have next := ih bank (C.next P h a ok) validTail dead
    simp only [transcript,List.cons_append,CHVStoppedHistory.decodeFrom,
      readRoot_encoded P C bank ⟨h,a,i⟩ stored,bind,Option.bind,ite_true]
    rw [OwfCommit.CHVStoppedHistory.afterReport_congr P C h a _ _ ok]
    simp only [OwfCommit.CHVStoppedHistory.afterReport,ite_true,next,Option.map_none]

/-- The same legal walk can lead to the failed read after the bank has
changed in any slots that this walk did not consume. -/
theorem decode_eq_none_after_walk (bank later : Bank₀) (walk : Walk P r k p q)
    (encoded : Encoded P bank initial walk)
    (same : ∀ i : Fin r, i.val < (transcript P walk).length → later i = bank i)
    (suffix : Transcript)
    (dead : CHVStoppedHistory.decodeFrom P later (remaining P walk) (position P walk)
      (reached P walk) (after P initial walk) suffix = none) :
    decode P later (transcript P walk ++ suffix) = none := by
  have unchanged := routeWalk_past P initial (transcript P walk) later bank le_rfl (by simpa using same)
  have kept := (routeWalk_sound P later initial _ walk
    (unchanged.trans (routeWalk_encoded P bank walk initial encoded))).2
  exact decodeFrom_eq_none_after_walk P later walk initial kept suffix dead

/-- An exchange must agree with both the decoded row and its successful
native report. This test applies equally to the final exchange. -/
theorem decodeFrom_bad_exchange (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (C : Context₀ (m+1) pos ctrl) (response wire : Message) (suffix : Transcript)
    (bad : ¬ ∃ (record : RecordAt P (⟨pos,k+m,ctrl⟩ : Site Q)) (b : Bool) (ctrl' : Q),
      readRoot P C bank = some record ∧ wire = encodeRow pos record.1 ∧ response = [b] ∧
      (P pos (k+m) ctrl record.1).report record.2.1 = some (b,ctrl')) :
    CHVStoppedHistory.decodeFrom P bank (m+1) pos ctrl C ((response,wire) :: suffix) = none := by
  cases result : CHVStoppedHistory.decodeFrom P bank (m+1) pos ctrl C ((response,wire) :: suffix) with
  | none => rfl
  | some decoded =>
    obtain ⟨path,encoded,written,_⟩ := decodeFrom_sound P bank C _ decoded result
    cases path with
    | next m pos ctrl h a b ctrl' ok tail =>
      obtain ⟨⟨i,stored⟩,_⟩ := encoded
      have whole : ([b],encodeRow pos h) :: encodeFrom (pos+1) (tail.typed P) =
          (response,wire) :: suffix := written
      injection whole with front _
      exact (bad ⟨⟨h,a,i⟩,b,ctrl',readRoot_encoded P C bank ⟨h,a,i⟩ stored,
        (congrArg Prod.snd front).symm,(congrArg Prod.fst front).symm,ok⟩).elim

/-- A fixed decoded record rejects whenever its row and native response
cannot jointly account for the wire. -/
theorem decodeFrom_bad_read (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (C : Context₀ (m+1) pos ctrl) (record : RecordAt P (⟨pos,k+m,ctrl⟩ : Site Q))
    (stored : readRoot P C bank = some record) (response wire : Message) (suffix : Transcript)
    (bad : ¬ ∃ (b : Bool) (ctrl' : Q), wire = encodeRow pos record.1 ∧ response = [b] ∧
      (P pos (k+m) ctrl record.1).report record.2.1 = some (b,ctrl')) :
    CHVStoppedHistory.decodeFrom P bank (m+1) pos ctrl C ((response,wire) :: suffix) = none := by
  apply decodeFrom_bad_exchange P bank C response wire suffix
  rintro ⟨other,b,ctrl',hit,row,reply,report⟩
  have equal := Option.some.inj (hit.symm.trans stored)
  subst other
  exact bad ⟨b,ctrl',row,reply,report⟩

/-- The next bank read is determined at the current depth. Later slots
can vary freely while this read and all previously consumed slots stay fixed. -/
theorem readRoot_eq_of_same_depth (bank later : Bank₀) {m pos : ℕ} {ctrl : Q}
    (C : Context₀ (m+1) pos ctrl)
    (same : ∀ i : Fin r, i.val = pos-p → later i = bank i) :
    readRoot P C later = readRoot P C bank := by
  have word := same _ (OwfCommit.CHVHistoryRouter.rootDepth_val P C)
  unfold readRoot
  rw [word]

end Decode

section Terminal

open PublicHashKey OperationalPooledCHV CHVPrefixExecution CHVCutTerminal CHVTerminalTrace
open private OwfCommit.CHVOutputOracle.Memory from OwfCommit.Extraction.CHV.OutputOracle
open private OwfCommit.CHVCutTerminal.axes from OwfCommit.Extraction.CHV.CutTerminal
open private OwfCommit.CHVTerminalTrace.branch_effect from OwfCommit.Extraction.CHV.TerminalTrace
attribute [local irreducible] ProtocolGrid.schedule

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (pick : Pick X) (ctrl : Coord X) (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "w₀" => (ThresholdParameters.output n 0 + (TreeSourceExtraction.pivots n (D n) - cut.val))
local notation "P₀" => (selectedRows X c j pick)
local notation "H₀" => (BankAt X c j pick ctrl cut)
local notation "d₀" => (X.recorder.circuit.memory)
local notation "G₀" => (Fin d₀ × H₀)
local notation "g₀" => (Fintype.card G₀)
local notation "vType" => ((Schedule (normal := normal) c j context).Context)
local notation "memType" => (OwfCommit.CHVOutputOracle.Memory X c)

/-- The terminal effect in the unflattened sender coordinates used by
the public row gates. -/
def globalEffect (wire : Transcript) (v : vType) (memory : memType) (b : Bool) : Matrix G₀ G₀ ℂ :=
  (readEffect (measurement X c j pick ctrl cut context wire v memory) b).submatrix
    (Fintype.equivFin G₀) (Fintype.equivFin G₀)

/-- Fixing the bank in the terminal effect recovers the exact native
decoder-selected effect on the sender's memory. -/
theorem effect_on_bank (wire : Transcript) (v : vType) (memory : memType) (bank : H₀) (b : Bool) :
    (globalEffect X c j pick ctrl cut context wire v memory b).submatrix (fun i => (i,bank)) (fun i => (i,bank)) =
      readEffect (terminal X c j context v pick memory (stop X c j pick ctrl cut wire bank)) b := by
  rw [globalEffect,measurement,controlled_effect]
  ext x y : 1
  simp [Matrix.submatrix_apply,CHVBlockwise.join,OwfCommit.CHVCutTerminal.axes,
    Matrix.blockDiagonal'_apply_eq]

private theorem basis_compress {A G : Type} [Fintype G] [DecidableEq G]
    (f : A → G) (J : Matrix G A ℂ) (E : Matrix G G ℂ)
    (entries : ∀ x i, J x i = if x = f i then 1 else 0) :
    Jᴴ * E * J = E.submatrix f f := by
  have left (i : A) (x : G) : (Jᴴ * E) i x = E (f i) x := by
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,entries,apply_ite,ite_mul]
  ext i j : 1
  simp [Matrix.mul_apply,left,entries,mul_ite]

theorem compress_on_bank (wire : Transcript) (v : vType) (memory : memType) (bank : H₀) (b : Bool) :
    (CHVRetainedTag.bankInjection P₀ bank)ᴴ * globalEffect X c j pick ctrl cut context wire v memory b *
        CHVRetainedTag.bankInjection P₀ bank =
      readEffect (terminal X c j context v pick memory (stop X c j pick ctrl cut wire bank)) b := by
  exact (basis_compress (fun i => (i,bank)) (CHVRetainedTag.bankInjection P₀ bank) _
    (fun _ _ => rfl)).trans (effect_on_bank X c j pick ctrl cut context wire v memory bank b)

private theorem trace_embed {A G : Type} [Fintype A] [Fintype G]
    (J : Matrix G A ℂ) (E : Matrix G G ℂ) (ρ : Matrix A A ℂ) :
    (E * embed J ρ).trace = (Jᴴ * E * J * ρ).trace := by
  simpa only [embed,Matrix.mul_assoc] using Matrix.trace_mul_cycle E (J * ρ) Jᴴ

private theorem branchOperator_effect {d : ℕ} (I : Instrument Bool d) (b : Bool) (ρ : Operator d) :
    (SourceRootReadout.branchOperator I b ρ).trace = (readEffect I b * ρ).trace := by
  simp only [SourceRootReadout.branchOperator,readEffect,Matrix.sum_mul,Matrix.trace_sum]
  exact Finset.sum_congr rfl fun _ _ => Matrix.trace_mul_cycle _ _ _

/-- The physical terminal scores an arbitrary unnormalized row memory in
its fixed bank, in the original native terminal instrument. -/
theorem score_on_bank (wire : Transcript) (v : vType) (memory : memType) (bank : H₀) (b : Bool)
    (ρ : Operator d₀) :
    (globalEffect X c j pick ctrl cut context wire v memory b *
      embed (CHVRetainedTag.bankInjection P₀ bank) ρ).trace =
      (SourceRootReadout.branchOperator
        (terminal X c j context v pick memory (stop X c j pick ctrl cut wire bank)) b ρ).trace := by
  rw [trace_embed,compress_on_bank,branchOperator_effect]

theorem score_on_bank_ref (wire : Transcript) (v : vType) (memory : memType) (bank : H₀) (b : Bool)
    {ref : ℕ} (ρ : JointOperator d₀ ref) :
    (withRef ref (globalEffect X c j pick ctrl cut context wire v memory b) *
      embed (withRef ref (CHVRetainedTag.bankInjection P₀ bank)) ρ).trace =
      ((terminal X c j context v pick memory (stop X c j pick ctrl cut wire bank)).branch b ρ).trace := by
  rw [trace_embed,OwfCommit.CHVTerminalTrace.branch_effect]
  change (((withRef ref (CHVRetainedTag.bankInjection P₀ bank))ᴴ *
    withRef ref (globalEffect X c j pick ctrl cut context wire v memory b) *
    withRef ref (CHVRetainedTag.bankInjection P₀ bank)) * ρ).trace = _
  simp only [withRef,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    compress_on_bank]
  rfl

theorem stop_on_encoded (bank : H₀) (path : Complete P₀ (k := w₀) cut.val 0 ctrl)
    (encoded : path.encoded P₀ bank (Context.initial P₀)) :
    stop X c j pick ctrl cut (encodeFrom 0 (path.typed P₀)) bank =
      some (⟨cut,(path.typed P₀,path.final P₀)⟩ : CHVQueryStrategy.Stop X) :=
  (stop_some_iff X c j pick ctrl cut _ bank _).mpr ⟨path,encoded,rfl,rfl⟩

theorem stop_zero (bank : BankAt X c j pick ctrl ⟨0,Nat.succ_pos _⟩) :
    stop X c j pick ctrl ⟨0,Nat.succ_pos _⟩ [] bank =
      some (⟨⟨0,Nat.succ_pos _⟩,((),ctrl)⟩ : CHVQueryStrategy.Stop X) := rfl

/-- A completed legal branch is scored with its exact typed transcript
and native control. The same statement includes the zero-row cut. -/
theorem accepted_on_encoded (bank : H₀) (path : Complete P₀ (k := w₀) cut.val 0 ctrl)
    (encoded : path.encoded P₀ bank (Context.initial P₀)) (v : vType) (memory : memType)
    {ref : ℕ} (ρ : JointOperator d₀ ref) :
    (withRef ref (globalEffect X c j pick ctrl cut context (encodeFrom 0 (path.typed P₀)) v memory true) *
      embed (withRef ref (CHVRetainedTag.bankInjection P₀ bank)) ρ).trace =
      ((terminal X c j context v pick memory (some ⟨cut,(path.typed P₀,path.final P₀)⟩)).branch true ρ).trace := by
  rw [score_on_bank_ref,stop_on_encoded X c j pick ctrl cut bank path encoded]

theorem score_on_abort (wire : Transcript) (v : vType) (memory : memType) (bank : H₀)
    (dead : stop X c j pick ctrl cut wire bank = none) {ref : ℕ} (ρ : JointOperator d₀ ref) :
    (withRef ref (globalEffect X c j pick ctrl cut context wire v memory true) *
      embed (withRef ref (CHVRetainedTag.bankInjection P₀ bank)) ρ).trace = 0 := by
  rw [score_on_bank_ref,dead,terminal_abort]

open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout

theorem score_on_abort_raw (wire : Transcript) (v : vType) (memory : memType) (bank : H₀)
    (dead : stop X c j pick ctrl cut wire bank = none) (ρ : Operator d₀) :
    (globalEffect X c j pick ctrl cut context wire v memory true *
      embed (CHVRetainedTag.bankInjection P₀ bank) ρ).trace = 0 := by
  rw [score_on_bank,dead]
  have abort := terminal_abort X c j context v pick memory (SourceRootReadout.unitReference ρ)
  rwa [SourceRootReadout.unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference] at abort

theorem terminal_abort_effect (v : vType) (memory : memType) :
    readEffect (terminal X c j context v pick memory none) true = 0 := by
  apply (readEffect_pos (terminal X c j context v pick memory none) true).trace_eq_zero_iff.mp
  have abort := terminal_abort X c j context v pick memory (SourceRootReadout.unitReference (1 : Operator d₀))
  rwa [SourceRootReadout.unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference,
    branchOperator_effect,Matrix.mul_one] at abort

/-- The physical cut test is the decoded terminal on the entire bank,
including blocks where the reported wire cannot be decoded. -/
theorem globalEffect_eq_history_terminal (wire : Transcript) (v : vType) (memory : memType) :
    globalEffect X c j pick ctrl cut context wire v memory true =
      CHVHistoryEffect.terminal P₀ (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
        (fun result => readEffect (terminal X c j context v pick memory (some ⟨cut,result⟩)) true) wire := by
  rw [globalEffect,measurement,controlled_effect]
  ext ⟨x,bank⟩ ⟨y,other⟩ : 1
  by_cases equal : bank = other
  · subst other
    cases read : decode P₀ bank wire <;>
      simp [Matrix.submatrix_apply,CHVBlockwise.join,OwfCommit.CHVCutTerminal.axes,
        Matrix.blockDiagonal'_apply_eq,CHVHistoryEffect.terminal,Matrix.blockDiagonal_apply,
        stop,read,terminal_abort_effect]
  · simp [Matrix.submatrix_apply,CHVBlockwise.join,OwfCommit.CHVCutTerminal.axes,
      Matrix.blockDiagonal'_apply,CHVHistoryEffect.terminal,Matrix.blockDiagonal_apply,equal]

end Terminal
end
end OwfCommit.CHVLeafScore
