import OwfCommit.Extraction.CHV.PublicHistoryTrace
import OwfCommit.Extraction.CHV.StoppedHistory
import OwfCommit.Extraction.CHV.TerminalTrace

/-! Use the CHV stopping depth itself when decoding a completed bank.
The unmeasured honest tail and final paired measurement still run at
this cut, including when no rewinding prefix was scheduled. -/
namespace OwfCommit.CHVCutTerminal
open ClassicalInteraction InteractiveHashing CHVGlobalPadding CHVHistoryRouter
open CHVStoppedHistory CHVPrefixExecution PublicHashKey OperationalPooledCHV
open CHVTerminalTrace HeavyParentInstrument Matrix
open scoped Classical
noncomputable section
attribute [local instance] nodeFintype
attribute [local irreducible] ProtocolGrid.schedule
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.CHVOutputOracle.Memory from OwfCommit.Extraction.CHV.OutputOracle
variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (pick : Pick X) (ctrl : Coord X)
local notation "m₀" => (TreeSourceExtraction.pivots n (D n))
local notation "k₀" => (ThresholdParameters.output n 0)
local notation "P₀" => (selectedRows X c j pick)
variable (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))
local notation "w₀" => (ThresholdParameters.output n 0 + (TreeSourceExtraction.pivots n (D n) - cut.val))

abbrev BankAt := Bank (Slot P₀ cut.val w₀ 0 ctrl)

def stop (wire : Transcript) (bank : BankAt X c j pick ctrl cut) : Option (CHVQueryStrategy.Stop X) :=
  (decode P₀ bank wire).map (fun p => ⟨cut,p⟩)

theorem stop_some_iff (wire : Transcript) (bank : BankAt X c j pick ctrl cut) (z : CHVQueryStrategy.Stop X) :
    stop X c j pick ctrl cut wire bank = some z ↔
      ∃ path : Complete P₀ (k := w₀) cut.val 0 ctrl,
        path.encoded P₀ bank (Context.initial P₀) ∧ encodeFrom 0 (path.typed P₀) = wire ∧
        (⟨cut,(path.typed P₀,path.final P₀)⟩ : CHVQueryStrategy.Stop X) = z := by
  unfold stop
  constructor
  · intro hit
    obtain ⟨p,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨path,valid,written,rfl⟩ := (decode_some_iff P₀ bank wire p).mp ok
    exact ⟨path,valid,written,rfl⟩
  · rintro ⟨path,valid,written,rfl⟩
    exact Option.map_eq_some_iff.mpr ⟨_,(decode_some_iff P₀ bank wire _).mpr ⟨path,valid,written,rfl⟩,rfl⟩

private def axes (H : Type) [Fintype H] (d : ℕ) : Fin (Fintype.card (Fin d × H)) ≃ Σ _ : H, Fin d :=
  (Fintype.equivFin (Fin d × H)).symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

variable {contexts : ℕ} (context : PMF (Fin contexts))
local notation "H₀" => (BankAt X c j pick ctrl cut)
local notation "d₀" => (X.recorder.circuit.memory)
local notation "vType" => ((Schedule (normal := normal) c j context).Context)
local notation "memType" => (OwfCommit.CHVOutputOracle.Memory X c)

def measurement (wire : Transcript) (v : vType) (memory : memType) :
    Instrument Bool (Fintype.card (Fin d₀ × H₀)) :=
  controlled (H := H₀) (d := d₀) (axes H₀ d₀)
    ((terminal X c j context v pick memory) ∘ (stop X c j pick ctrl cut wire))

theorem accepting_trace (wire : Transcript) (v : vType) (memory : memType) {ref : ℕ}
    (ρ : JointOperator (Fintype.card (Fin d₀ × H₀)) ref) :
    ((measurement X c j pick ctrl cut context wire v memory).branch true ρ).trace =
      ∑ h : H₀, (stop X c j pick ctrl cut wire h).elim 0 (fun s =>
        ((terminal X c j context v pick memory (some s)).branch true
          (slice (H := H₀) (d := d₀) (axes H₀ d₀) ρ h)).trace) :=
  controlled_stop_trace (H := H₀) (d := d₀) (axes H₀ d₀)
    (terminal X c j context v pick memory) (stop X c j pick ctrl cut wire) ρ
    (terminal_abort X c j context v pick memory)

private theorem controlled_tag {H : Type} [Fintype H] {d : ℕ} (J : H → Instrument Bool d)
    (b : Bool) (tag : H → Bool) :
    CHVAbsorbingHistory.Sectorwise (fun x : Fin d × H => tag x.2)
      ((NativeSenderOpening.readEffect (controlled (H := H) (d := d) (axes H d) J) b).submatrix
        (Fintype.equivFin (Fin d × H)) (Fintype.equivFin (Fin d × H))) := by
  rw [controlled_effect]
  intro x y diff
  have distinct : x.2 ≠ y.2 := fun e => diff (congrArg tag e)
  change (blockDiagonal' (fun h => NativeSenderOpening.readEffect (J h) b))
    (axes H d (Fintype.equivFin (Fin d × H) x)) (axes H d (Fintype.equivFin (Fin d × H) y)) = 0
  have coord (z : Fin d × H) : axes H d (Fintype.equivFin (Fin d × H) z) = ⟨z.2,z.1⟩ := by
    simp [axes]
  simp [coord,Matrix.blockDiagonal'_apply,distinct]

/-- The actual joint terminal score preserves every slot of the
completed prefix, including at a cut strictly before the final pivot. -/
theorem measurement_sectorwise (wire : Transcript) (v : vType) (memory : memType)
    (a : Fin cut.val) (word : Slot P₀ cut.val w₀ 0 ctrl a) (b : Bool) :
    CHVAbsorbingHistory.Sectorwise
      (CHVPublicHistoryTrace.tagged (r := cut.val) (k := w₀) (p := 0) (q := ctrl) P₀ a word)
      ((NativeSenderOpening.readEffect (measurement X c j pick ctrl cut context wire v memory) b).submatrix
        (Fintype.equivFin (Fin d₀ × H₀)) (Fintype.equivFin (Fin d₀ × H₀))) :=
  controlled_tag (d := d₀) ((terminal X c j context v pick memory) ∘ (stop X c j pick ctrl cut wire))
    b (fun h : H₀ => decide (h a = word))

end
end OwfCommit.CHVCutTerminal
