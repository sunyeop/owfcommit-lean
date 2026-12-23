import V19CandidateReadoutToggle
import V19CandidateDilationCertificate
import V19FiniteFlagPhase

/-! Compile the CHV candidate label writer to addressed X, CNOT and Toffoli.
The explicit table uses one row for each valid native environment index. -/
namespace OwfCommit.V19CandidateReadout

open Matrix SimulatorCost TwoPhaseCommitment RewindCircuit ProverInstruments
open V19FiniteGateSet V19FiniteFlagPhase V19CandidateReadoutToggle V19CandidateDilationFlag
open V19SZKPhaseToggle V19SZKPhaseColumns

set_option maxHeartbeats 420000

private def environmentAt {e w : ℕ} (h : w ≤ 2^e) (j : Fin w) : Bits e :=
  (basis e).symm (Fin.castLE h j)

private def environments {e w : ℕ} (h : w ≤ 2^e) : List (Bits e) :=
  (List.finRange w).map (environmentAt h)

/-- Invalid indices need no table rows. The candidate wires start with the
same fixed flag and payload layout as the previous abstract writer. -/
def table {n e w : ℕ} (h : w ≤ 2^e) (read : Fin w → Option (Bits n)) :
    List (Bits e × Bits (n+1)) :=
  (environments h).map fun b => (b, mask read b)

@[simp] theorem table_length {n e w : ℕ} (h : w ≤ 2^e) (read : Fin w → Option (Bits n)) :
    (table h read).length = w := by
  simp [table,environments]

private theorem environmentAt_injective {e w : ℕ} (h : w ≤ 2^e) : Function.Injective (environmentAt h) := by
  intro i j same
  have eq := (basis e).symm.injective same
  exact Fin.ext (congrArg (fun k : Fin (2^e) => k.val) eq)

private theorem environments_nodup {e w : ℕ} (h : w ≤ 2^e) : (environments h).Nodup :=
  (List.nodup_finRange w).map (environmentAt_injective h)

private theorem mem_environments {e w : ℕ} (h : w ≤ 2^e) (x : Bits e) :
    x ∈ environments h ↔ (basis e x).val < w := by
  rw [environments,List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    simp [environmentAt]
  · intro ok
    refine ⟨⟨(basis e x).val,ok⟩,List.mem_finRange _,?_⟩
    apply (basis e).injective
    simp only [environmentAt,Equiv.apply_symm_apply]
    exact Fin.ext rfl

private theorem selectedMask_map {e out : ℕ} (keys : List (Bits e)) (nodup : keys.Nodup)
    (value : Bits e → Bits out) (x : Bits e) (i : Fin out) :
    selectedMask (keys.map fun b => (b,value b)) x i = if x ∈ keys then value x i else false := by
  induction keys with
  | nil => rfl
  | cons b tail ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp nodup
    by_cases same : x = b
    · subst x
      simp [selectedMask, ih rest, notin]
    · simp [selectedMask, ih rest, same]

theorem selectedMask_table {n e w : ℕ} (h : w ≤ 2^e) (read : Fin w → Option (Bits n))
    (x : Bits e) (i : Fin (n+1)) : selectedMask (table h read) x i = mask read x i := by
  rw [table,selectedMask_map _ (environments_nodup h)]
  by_cases valid : (basis e x).val < w
  · rw [ite_eq_left ((mem_environments h x).mpr valid)]
  · rw [ite_eq_right (fun m => valid ((mem_environments h x).mp m))]
    cases i using Fin.cases <;> simp [mask,label,valid]

def physicalWord {n e w : ℕ} (positive : 1 ≤ n) (h : w ≤ 2^e) (read : Fin w → Option (Bits n)) :
    WireWord (n+1+e) := reversibleWord (word (by omega : 2 ≤ n+1) (table h read))

theorem physicalWord_length {n e w : ℕ} (positive : 1 ≤ n) (h : w ≤ 2^e) (read : Fin w → Option (Bits n)) :
    (physicalWord positive h read).length ≤ w*(n+1)*(2*e+(e+1)^3) := by
  simpa only [physicalWord,reversibleWord_length,table_length] using
    (word_length (by omega : 2 ≤ n+1) (table h read))

theorem writer_execute {n e w : ℕ} (positive : 1 ≤ n) (h : w ≤ 2^e)
    (read : Fin w → Option (Bits n)) (x : Bits (n+1+e)) :
    execute (word (by omega : 2 ≤ n+1) (table h read)) x = writer read x := by
  apply (splitTape (n+1) e).injective
  rw [writer_split]
  apply Prod.ext <;> funext i
  · change execute (word _ (table h read)) x (outputWire e i) =
      xor (x (outputWire e i)) (mask read (environment x) i)
    rw [word_output,selectedMask_table]
  · exact congrFun (word_environment _ _ x) i

open private OwfCommit.V19FiniteFlagPhase.execPerm OwfCommit.V19FiniteFlagPhase.execPerm_apply
  from V19FiniteFlagPhase

noncomputable section

/-- Exact operator equality on the whole register, including superpositions
of routes and every initial value of the output wires. -/
theorem physicalWord_exact {n e w : ℕ} (positive : 1 ≤ n) (h : w ≤ 2^e) (read : Fin w → Option (Bits n)) :
    run (physicalWord positive h read) = (gate (e := e) read).val := by
  rw [physicalWord,reversibleWord_exact]
  change column ((basis (n+1+e)).permCongr
      (OwfCommit.V19FiniteFlagPhase.execPerm (word _ (table h read)))) (fun _ => 1) =
    column ((basis (n+1+e)).permCongr (writer read)) (fun _ => 1)
  congr 1
  funext i
  simp only [Equiv.permCongr_apply,OwfCommit.V19FiniteFlagPhase.execPerm_apply]
  rw [writer_execute positive h read]

end

/-- Serialize the earlier physical work and the generated label writer as
one chronological opcode block. -/
abbrev finish {n e w : ℕ} (front : WireWord (n+1+e)) (positive : 1 ≤ n) (h : w ≤ 2^e)
    (read : Fin w → Option (Bits n)) : V19GateStream.Block :=
  ⟨n+1+e,front ++ physicalWord positive h read,[],[]⟩

theorem finish_decodes {n e w : ℕ} (front : WireWord (n+1+e)) (positive : 1 ≤ n) (h : w ≤ 2^e)
    (read : Fin w → Option (Bits n)) :
    V19GateStream.decode (V19GateStream.encode (finish front positive h read)) =
      some (finish front positive h read) := V19GateStream.decode_encode _

open V19UniformInverter V19HeavyParentInstrument SourceStopExecution
open V19CandidateDilation V19CandidateDilationStages
open private OwfCommit.V19CandidateDilation.decode OwfCommit.V19CandidateDilation.systemIndex
  from V19CandidateDilation
open private OwfCommit.V19UniformInverter.state_eq from V19UniformInverter
open scoped Matrix.Norms.L2Operator

noncomputable section

theorem finish_opcodes {n e w : ℕ} (front : WireWord (n+1+e)) (positive : 1 ≤ n) (h : w ≤ 2^e)
    (read : Fin w → Option (Bits n)) :
    blockWord .chronological (finish front positive h read) = front ++ physicalWord positive h read := by
  change List.append (front ++ physicalWord positive h read) (List.append [] []) = _
  simp

theorem finish_run {n e w : ℕ} (front : WireWord (n+1+e)) (positive : 1 ≤ n) (h : w ≤ 2^e)
    (read : Fin w → Option (Bits n)) :
    run (blockWord .chronological (finish front positive h read)) = (gate (e := e) read).val * run front := by
  rw [finish_opcodes,run_append,physicalWord_exact]

private def nativeRead {n m : ℕ} (P : Program (Option (Bits n)) m) (r : ℕ) :
    Fin (V19CHVSourceInput.dimension P r) → Option (Bits n) :=
  OwfCommit.V19CandidateDilation.decode P ∘ OwfCommit.V19CandidateDilation.systemIndex (r := r)

abbrev finishNative {n e m r : ℕ} (P : Program (Option (Bits n)) m) (front : WireWord (n+1+e))
    (positive : 1 ≤ n) (h : V19CHVSourceInput.dimension P r ≤ 2^e) : V19GateStream.Block :=
  finish front positive h (nativeRead P r)

@[simp] theorem finishNative_decodes {n e m r : ℕ} (P : Program (Option (Bits n)) m)
    (front : WireWord (n+1+e)) (positive : 1 ≤ n) (h : V19CHVSourceInput.dimension P r ≤ 2^e) :
    V19GateStream.decode (V19GateStream.encode (finishNative P front positive h)) =
      some (finishNative P front positive h) := V19GateStream.decode_encode _

/-- The literal finite gate word for the selected native candidate report. -/
def nativeWriterWord {n e m r : ℕ} (P : Program (Option (Bits n)) m) (positive : 1 ≤ n)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) : WireWord (n+1+e) :=
  physicalWord positive h (nativeRead P r)

theorem nativeWriterWord_exact {n e m r : ℕ} (P : Program (Option (Bits n)) m) (positive : 1 ≤ n)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) :
    run (nativeWriterWord P positive h) = (labelWriterFor (e := e) P r).val :=
  physicalWord_exact positive h (nativeRead P r)

theorem nativeWriterWord_length {n e m r : ℕ} (P : Program (Option (Bits n)) m) (positive : 1 ≤ n)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) :
    (nativeWriterWord P positive h).length ≤ V19CHVSourceInput.dimension P r*(n+1)*(2*e+(e+1)^3) :=
  physicalWord_length positive h (nativeRead P r)

/-- A block for the existing word certificate. Its approximation budget is zero. -/
def nativeWriterBlock {n e m r : ℕ} (P : Program (Option (Bits n)) m) (positive : 1 ≤ n)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) : V19InverterWordCertificate.Block (n+1+e) :=
  ⟨nativeWriterWord P positive h,labelWriterFor P r⟩

theorem nativeWriterBlock_error {n e m r : ℕ} (P : Program (Option (Bits n)) m) (positive : 1 ≤ n)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) : (nativeWriterBlock P positive h).pair.error = 0 := by
  rw [V19InverterWordCertificate.Block.pair,V19InverterWordCertificate.wordPair_error]
  change 2*‖(labelWriterFor (e := e) P r).val - run (nativeWriterWord P positive h)‖ = 0
  rw [nativeWriterWord_exact,sub_self,norm_zero,mul_zero]

theorem blockUnitary_append_writer {n e m r : ℕ} (P : Program (Option (Bits n)) m) (positive : 1 ≤ n)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) (front : List (V19InverterWordCertificate.Block (n+1+e))) :
    blockUnitary (front ++ [nativeWriterBlock P positive h]) = labelWriterFor P r * blockUnitary front := by
  induction front with
  | nil => simp [blockUnitary,nativeWriterBlock]
  | cons b rest ih => simp [blockUnitary,ih,mul_assoc]

/-- When the earlier physical word implements preparation and forward, the
decoded opcode block has the exact native candidate law. -/
theorem finish_native_law {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (ψ : OpeningSpace (m*r))
    (same : SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) = ρ.density)
    (positive : 1 ≤ n) (h : V19CHVSourceInput.dimension P r ≤ 2^e)
    (prep : V19InverterWordCertificate.UnitaryAt (n+1+e)) (front : WireWord (n+1+e))
    (prepares : (fun i => prep.val i (zeroBasis (n+1+e))) = preparedColumnFor P ψ h)
    (forward : run front = (paddedForwardFor P h * prep).val) :
    runBlock .chronological layout n (finishNative P front positive h) = V19CHVJointOracle.labels P ρ := by
  let U := labelWriterFor (e := e) P r * paddedForwardFor P h * prep
  have run_eq : run (front ++ nativeWriterWord P positive h) = U.val := by
    rw [run_append,nativeWriterWord_exact,forward]
    change (labelWriterFor (e := e) P r).val * ((paddedForwardFor P h).val * prep.val) =
      ((labelWriterFor (e := e) P r).val * (paddedForwardFor P h).val) * prep.val
    rw [Matrix.mul_assoc]
  have state_eq : runState (front ++ nativeWriterWord P positive h) (zeroState (n+1+e)) =
      Quantum.rotate U (zeroState (n+1+e)) := by
    apply OwfCommit.V19UniformInverter.state_eq
    rw [runState_density,run_eq]
    rfl
  have law : (born (front ++ nativeWriterWord P positive h)).map (layout.read n (n+1+e)) =
      V19CHVJointOracle.labels P ρ := by
    rw [born,state_eq]
    exact staged_law_of_reduced P ρ ψ same h prep prepares
  have opcodes : blockWord .chronological (finishNative P front positive h) =
      front ++ nativeWriterWord P positive h := finish_opcodes front positive h (nativeRead P r)
  have fit : layout.Fits n (finishNative P front positive h).qubits := layout_fits n e
  unfold runBlock
  rw [ite_eq_left fit]
  exact (congrArg (fun ops : WireWord (n+1+e) => (born ops).map (layout.read n (n+1+e))) opcodes).trans law

end
end OwfCommit.V19CandidateReadout
