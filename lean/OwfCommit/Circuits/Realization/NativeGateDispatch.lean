import OwfCommit.Circuits.Realization.NativeGateValidation
import OwfCommit.Extraction.CHV.StartupRoutingWires

/-! The shared validation and dispatch word keeps the original presence and
data lanes. It prepares and erases its own controlled-dispatch bank. -/
namespace OwfCommit.NativeGateDispatch

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open CHVStartupWirePadding (padWord pairBasis)
open CHVStartupRoutingWires (renameWord)
open OpeningControlledGate (Word)
open ReversibleTransducerLogic (Layout Test)
open AdaptivePhysicalStream (zeros)
open DeclaredWidthValidator (graph)

open private OwfCommit.CHVStartupRoutingWires.renameBits
  OwfCommit.CHVStartupRoutingWires.renameBasis OwfCommit.CHVStartupRoutingWires.renameBasis_apply
  OwfCommit.CHVStartupRoutingWires.run_rename_entry from OwfCommit.Extraction.CHV.StartupRoutingWires
open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.GatePayloadHeaderExecution.source from OwfCommit.Circuits.Gates.GatePayloadHeaderExecution
open private OwfCommit.ReversibleTransducerSchedule.inputWire OwfCommit.ReversibleTransducerSchedule.outputWire
  OwfCommit.ReversibleTransducerSchedule.start_input OwfCommit.ReversibleTransducerSchedule.start_output
  from OwfCommit.Machines.ReversibleTransducerSchedule

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev checkerWidth (m lower : ℕ) := LiteralPathCircuit.qubits (m := m) (graph m lower)
abbrev payloadWidth (q m : ℕ) := GatePayloadHeaderExecution.total q m
abbrev dispatcherWidth (q m : ℕ) := payloadWidth q m+2
abbrev width (q m lower : ℕ) := checkerWidth m lower+dispatcherWidth q m

abbrev checker (m lower : ℕ) : Word (checkerWidth m lower) :=
  LiteralPathCircuit.compile (m := m) (graph m lower) (DeclaredWidthValidator.start m) DeclaredWidthValidator.finish

def decision {m : ℕ} (lower : ℕ) (present data : Bits m) : Bool :=
  LiteralPathCircuit.accepts (graph m lower) (DeclaredWidthValidator.start m) DeclaredWidthValidator.finish present data

private def checkedBits {m : ℕ} (lower : ℕ) (present data : Bits m) (v : Bool) : Bits (checkerWidth m lower) :=
  LiteralPathCircuit.registers (graph m lower) present data (fun _ => v)

private def prepend {p r : ℕ} (left : Bits p) : Fin (2^r) ↪ Fin (2^(p+r)) where
  toFun i := pairBasis p r (basis p left,i)
  inj' := fun _ _ eq => congrArg Prod.snd ((pairBasis p r).injective eq)

private def dispatchBits {q m : ℕ} (x : Bits q) (copied : Bits m) (enabled : Bool) : Bits (dispatcherWidth q m) :=
  OpeningNativeControl.bits enabled (GatePayloadHeaderExecution.cells x copied (zeros m))

private def combined {q m : ℕ} (lower : ℕ) (x : Bits q) (present data copied : Bits m)
    (value enabled : Bool) : Bits (width q m lower) :=
  Fin.append (checkedBits lower present data value) (dispatchBits x copied enabled)

def bank {m : ℕ} (q lower : ℕ) (present data copied : Bits m) (value enabled : Bool) :=
  (ValidatedAdaptiveWord.bank q copied enabled).trans (prepend (checkedBits lower present data value))

def inputBank {m : ℕ} (q lower : ℕ) (present data : Bits m) :=
  bank q lower present data (zeros m) false false

private theorem bank_at {q m : ℕ} (lower : ℕ) (x : Bits q) (present data copied : Bits m) (value enabled : Bool) :
    bank q lower present data copied value enabled (basis q x) = basis _ (combined lower x present data copied value enabled) := by
  simp only [bank,Function.Embedding.trans_apply,ValidatedAdaptiveWord.bank,GatePayloadHeaderExecution.stored_at,
    OpeningNativeControl.encoding_at,prepend,Function.Embedding.coeFn_mk,
    CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply,combined,dispatchBits]

private def exchange (p r : ℕ) : Fin (p+r) ≃ Fin (r+p) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin p) (Fin r)).trans finSumFinEquiv)

@[simp] private theorem exchange_left {p r : ℕ} (i : Fin p) : exchange p r (Fin.castAdd r i) = Fin.natAdd r i := by
  change exchange p r (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inr i)
  simp [exchange]

@[simp] private theorem exchange_right {p r : ℕ} (i : Fin r) : exchange p r (Fin.natAdd p i) = Fin.castAdd p i := by
  change exchange p r (finSumFinEquiv (.inr i)) = finSumFinEquiv (.inl i)
  simp [exchange]

private theorem exchange_basis (p r : ℕ) (j : Fin (2^r)) (i : Fin (2^p)) :
    OwfCommit.CHVStartupRoutingWires.renameBasis (exchange r p) (pairBasis r p (j,i)) = pairBasis p r (i,j) := by
  simp only [CHVStartupWirePadding.pairBasis_apply,OwfCommit.CHVStartupRoutingWires.renameBasis_apply]
  apply congrArg (basis (p+r))
  funext k
  obtain ⟨l,rfl⟩ := (exchange r p).surjective k
  simp only [OwfCommit.CHVStartupRoutingWires.renameBits,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) l <;> simp only [exchange_left,exchange_right,Fin.append_left,Fin.append_right]

private def onRight (p : ℕ) {r : ℕ} (code : Word r) : Word (p+r) := renameWord (exchange r p) (padWord p code)

private theorem onRight_entry {p r : ℕ} (code : Word r) (i j : Fin (2^p)) (x y : Fin (2^r)) :
    run (onRight p code) (pairBasis p r (i,x)) (pairBasis p r (j,y)) = if i = j then run code x y else 0 := by
  rw [← exchange_basis p r x i,← exchange_basis p r y j,onRight,
    OwfCommit.CHVStartupRoutingWires.run_rename_entry,CHVStartupWirePadding.run_pad_entry]

noncomputable section
open scoped Classical

private theorem onRight_column {p r : ℕ} (code : Word r) (left : Bits p) :
    run (onRight p code) * ProverResponseLaw.insert (prepend left) =
      ProverResponseLaw.insert (prepend left) * run code := by
  ext a b : 1
  obtain ⟨⟨i,x⟩,rfl⟩ := (pairBasis p r).surjective a
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change run (onRight p code) (pairBasis p r (i,x)) (pairBasis p r (basis p left,b)) = _
  rw [onRight_entry]
  by_cases h : i = basis p left
  · subst i
    rw [ite_eq_left rfl]
    exact (OwfCommit.NativeResponseSectors.insert_mul_entry (run code) (prepend left) x b).symm
  · rw [ite_eq_right h]
    symm
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    intro ⟨j,same⟩
    exact h (congrArg Prod.fst ((pairBasis p r).injective same)).symm

private theorem val_entry {q m : ℕ} (lower : ℕ) (present data copied : Bits m) (value enabled : Bool) :
    run (padWord (dispatcherWidth q m) (checker m lower)) *
        ProverResponseLaw.insert (bank q lower present data copied value enabled) =
      ProverResponseLaw.insert (bank q lower present data copied (xor value (decision lower present data)) enabled) := by
  ext i j : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective j
  obtain ⟨⟨a,b⟩,rfl⟩ := (pairBasis (checkerWidth m lower) (dispatcherWidth q m)).surjective i
  simp only [bank,prepend]
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change run (padWord _ (checker m lower)) (pairBasis _ _ (a,b))
      (pairBasis _ _ (basis _ (checkedBits lower present data value),ValidatedAdaptiveWord.bank q copied enabled (basis q x))) = _
  rw [CHVStartupWirePadding.run_pad_entry]
  obtain ⟨bits,rfl⟩ := (basis (checkerWidth m lower)).surjective a
  have result := LiteralPathCircuit.run_entry (m := m) (graph m lower) (DeclaredWidthValidator.start m)
    DeclaredWidthValidator.finish present data (fun _ => value) bits
  change run (checker m lower) (basis _ bits) (basis _ (checkedBits lower present data value)) =
    (if bits = checkedBits lower present data (xor value (decision lower present data)) then 1 else 0) at result
  rw [result]
  simp only [ProverResponseLaw.insert,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,
    (pairBasis (checkerWidth m lower) (dispatcherWidth q m)).injective.eq_iff,Prod.mk.injEq,
    (basis (checkerWidth m lower)).injective.eq_iff]
  split <;> split <;> simp_all

end

private abbrev stateWidth (m lower : ℕ) := LiteralPathCircuit.width m (DeclaredWidthValidator.states m) (graph m lower)

private def checkerData (q m lower : ℕ) (i : Fin m) : Fin (width q m lower) :=
  Fin.castAdd (dispatcherWidth q m) (OwfCommit.ReversibleTransducerSchedule.inputWire (m+m)
    (stateWidth m lower) 1 (2*m+1) (LiteralPathCircuit.inputCoord m (.inr i)))

private def checkerValue (q m lower : ℕ) : Fin (width q m lower) :=
  Fin.castAdd (dispatcherWidth q m) (OwfCommit.ReversibleTransducerSchedule.outputWire (m+m)
    (stateWidth m lower) 1 (2*m+1) (0 : Fin 1))

private def dispatcherData (q m lower : ℕ) (i : Fin m) : Fin (width q m lower) :=
  Fin.natAdd (checkerWidth m lower) (OpeningNativeControl.dataWire (OwfCommit.GatePayloadHeaderExecution.source q m i))

private def dispatcherEnable (q m lower : ℕ) : Fin (width q m lower) :=
  Fin.natAdd (checkerWidth m lower) (OpeningNativeControl.enableWire (payloadWidth q m))

private def dispatcherSpare (q m lower : ℕ) : Fin (width q m lower) :=
  Fin.natAdd (checkerWidth m lower) (OpeningNativeControl.scratchWire (payloadWidth q m))

@[simp] private theorem checkerData_val (q m lower : ℕ) (i : Fin m) :
    (checkerData q m lower i).val = m+i.val := rfl

@[simp] private theorem checkerValue_val (q m lower : ℕ) :
    (checkerValue q m lower).val = (m+m)+(2*m+1+1)*stateWidth m lower := by
  simp only [checkerValue,OwfCommit.ReversibleTransducerSchedule.outputWire,Fin.val_castAdd,
    Function.Embedding.coeFn_mk,Fin.val_zero,Nat.add_zero]

private abbrev rawOffset (q m : ℕ) := OpcodeBoundariesPhysical.width q m

@[simp] private theorem dispatcherData_val (q m lower : ℕ) (i : Fin m) :
    (dispatcherData q m lower i).val = checkerWidth m lower+(rawOffset q m+i.val) := rfl

@[simp] private theorem dispatcherEnable_val (q m lower : ℕ) :
    (dispatcherEnable q m lower).val = checkerWidth m lower+payloadWidth q m := by rfl

@[simp] private theorem dispatcherSpare_val (q m lower : ℕ) :
    (dispatcherSpare q m lower).val = checkerWidth m lower+(payloadWidth q m+1) := by rfl

private theorem ne_val {w : ℕ} {a b : Fin w} (h : a.val ≠ b.val) : a ≠ b :=
  fun eq => h (congrArg Fin.val eq)

private def withLast {m w : ℕ} (a : Fin m → Fin w) (b : Fin w) (inj : Function.Injective a) (ne : ∀ j, a j ≠ b) :
    Fin (m+1) ↪ Fin w where
  toFun := Fin.lastCases b a
  inj' i j := by
    refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
    · simp
    · simpa using fun eq => ((ne l) eq.symm).elim
    · simpa using fun eq => ((ne k) eq).elim
    · simpa using fun eq => congrArg Fin.castSucc (inj eq)

@[simp] private theorem withLast_left {m w : ℕ} {a : Fin m → Fin w} {b : Fin w} {inj ne} (j : Fin m) :
    withLast a b inj ne j.castSucc = a j := by
  change Fin.lastCases b a j.castSucc = a j
  exact Fin.lastCases_castSucc _

@[simp] private theorem withLast_right {m w : ℕ} {a : Fin m → Fin w} {b : Fin w} {inj ne} :
    withLast a b inj ne (Fin.last m) = b := by
  change Fin.lastCases b a (Fin.last m) = b
  exact Fin.lastCases_last

private def readWires (q m lower : ℕ) : Fin (m+1) ↪ Fin (width q m lower) :=
  withLast (checkerData q m lower) (checkerValue q m lower)
    (by intro i j eq; apply Fin.ext; have h := congrArg Fin.val eq; simp only [checkerData_val] at h; omega)
    (by intro i; apply ne_val; simp only [checkerData_val,checkerValue_val]; have hi := i.isLt; omega)

private def writeWires (q m lower : ℕ) : Fin (m+1) ↪ Fin (width q m lower) :=
  withLast (dispatcherData q m lower) (dispatcherEnable q m lower)
    (by intro i j eq; apply Fin.ext; have h := congrArg Fin.val eq; simp only [dispatcherData_val] at h; omega)
    (by intro i; apply ne_val; simp only [dispatcherData_val,dispatcherEnable_val,payloadWidth,GatePayloadHeaderExecution.total,rawOffset]; have hi := i.isLt; omega)

private theorem read_low (q m lower : ℕ) (i : Fin (m+1)) : (readWires q m lower i).val < checkerWidth m lower := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [readWires,withLast_right,withLast_left]
  · exact (OwfCommit.ReversibleTransducerSchedule.outputWire (m+m) (stateWidth m lower) 1 (2*m+1) 0).isLt
  · exact (OwfCommit.ReversibleTransducerSchedule.inputWire (m+m) (stateWidth m lower) 1 (2*m+1)
      (LiteralPathCircuit.inputCoord m (.inr j))).isLt

private theorem write_high (q m lower : ℕ) (i : Fin (m+1)) : checkerWidth m lower ≤ (writeWires q m lower i).val := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [writeWires,withLast_right,withLast_left,
    dispatcherData_val,dispatcherEnable_val] <;> omega

private def wires (q m lower : ℕ) : Layout (width q m lower) (m+1) (m+1) where
  input := readWires q m lower
  output := writeWires q m lower
  spare := dispatcherSpare q m lower
  input_ne_output i j := ne_val ((read_low q m lower i).trans_le (write_high q m lower j)).ne
  input_ne_spare i := ne_val ((read_low q m lower i).trans_le (by simp only [dispatcherSpare_val]; omega)).ne
  output_ne_spare i := by
    apply ne_val
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [writeWires,withLast_right,dispatcherEnable_val,dispatcherSpare_val]; omega
    · simp only [writeWires,withLast_left,dispatcherData_val,dispatcherSpare_val,payloadWidth,GatePayloadHeaderExecution.total,rawOffset]
      have h := j.isLt
      omega

private def copyTests {m : ℕ} (j : Fin (m+1)) : List (Test (m+1)) := [⟨[(j,true)],by simp⟩]

private def copy (q m lower : ℕ) : Word (width q m lower) := ReversibleTransducerLogic.word (wires q m lower) copyTests

private theorem copy_eval {m : ℕ} (j : Fin (m+1)) (s : Bits (m+1)) :
    ReversibleTransducerLogic.eval (copyTests j) s = s j := by
  cases e : s j <;> simp [copyTests,ReversibleTransducerLogic.eval,Test.eval,e]

private theorem copy_bound (q m lower : ℕ) : (copy q m lower).length ≤ 10*(m+1) := by
  have law := ReversibleTransducerLogic.word_length (wires q m lower) copyTests 1
    (by intro j u h; simp [copyTests] at h; subst u; exact le_rfl)
  simpa [copy,copyTests] using law

private theorem read_data {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) (i : Fin m) :
    combined lower x present data raw v e (checkerData q m lower i) = data i := by
  simp only [combined,checkerData,Fin.append_left,checkedBits,LiteralPathCircuit.registers,
    OwfCommit.ReversibleTransducerSchedule.start_input,LiteralPathCircuit.inputBits_at,Sum.elim_inr]

private theorem read_value {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) :
    combined lower x present data raw v e (checkerValue q m lower) = v := by
  simp only [combined,checkerValue,Fin.append_left,checkedBits,LiteralPathCircuit.registers,
    OwfCommit.ReversibleTransducerSchedule.start_output]

private theorem write_data {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) (i : Fin m) :
    combined lower x present data raw v e (dispatcherData q m lower i) = raw i := by
  simp only [combined,dispatcherData,Fin.append_right,dispatchBits,OpeningNativeControl.bits_data,
    GatePayloadHeaderExecution.cells,OwfCommit.GatePayloadHeaderExecution.source,Fin.append_left]

private theorem write_value {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) :
    combined lower x present data raw v e (dispatcherEnable q m lower) = e := by
  simp only [combined,dispatcherEnable,Fin.append_right,dispatchBits,OpeningNativeControl.bits_enable]

private theorem sameOutside {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw raw' : Bits m) (v e e' : Bool)
    (i : Fin (width q m lower)) (outside : ∀ j, i ≠ writeWires q m lower j) :
    combined lower x present data raw v e i = combined lower x present data raw' v e' i := by
  revert outside
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro; simp only [combined,Fin.append_left]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · intro; simp only [combined,Fin.append_right,dispatchBits,OpeningNativeControl.bits_data,
          GatePayloadHeaderExecution.cells,Fin.append_left]
      · refine Fin.addCases (fun s => ?_) (fun s => ?_) l
        · intro outside
          have same : writeWires q m lower s.castSucc = dispatcherData q m lower s := withLast_left _
          exact (outside s.castSucc same.symm).elim
        · intro; simp only [combined,Fin.append_right,dispatchBits,OpeningNativeControl.bits_data,
            GatePayloadHeaderExecution.cells]
    · fin_cases k
      · intro outside
        have same : writeWires q m lower (Fin.last m) = dispatcherEnable q m lower := withLast_right
        exact (outside (Fin.last m) same.symm).elim
      · intro
        simp only [combined,Fin.append_right]
        change dispatchBits x raw e (OpeningNativeControl.scratchWire (payloadWidth q m)) =
          dispatchBits x raw' e' (OpeningNativeControl.scratchWire (payloadWidth q m))
        simp only [dispatchBits,OpeningNativeControl.bits_scratch]

private theorem copy_bits {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) :
    ReversibleTransducerLogic.apply (wires q m lower) copyTests (combined lower x present data raw v e) =
      combined lower x present data (fun i => xor (raw i) (data i)) v (xor e v) := by
  funext a
  by_cases selected : ∃ j, a = writeWires q m lower j
  · obtain ⟨j,rfl⟩ := selected
    change ReversibleTransducerLogic.apply (wires q m lower) copyTests (combined lower x present data raw v e)
      ((wires q m lower).output j) = _
    rw [ReversibleTransducerLogic.apply_output,copy_eval]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [wires,writeWires,readWires,withLast_right,ReversibleTransducerLogic.read,read_value,write_value]
    · simp only [wires,writeWires,readWires,withLast_left,ReversibleTransducerLogic.read,read_data,write_data]
  · have outside : ∀ j, a ≠ writeWires q m lower j := fun j h => selected ⟨j,h⟩
    rw [ReversibleTransducerLogic.apply_other _ _ _ _ outside]
    exact sameOutside lower x present data raw _ v e _ a outside

noncomputable section

private theorem copied {q m : ℕ} (lower : ℕ) (present data raw : Bits m) (value enable : Bool) :
    run (copy q m lower) * ProverResponseLaw.insert (bank q lower present data raw value enable) =
      ProverResponseLaw.insert (bank q lower present data (fun i => xor (raw i) (data i)) value (xor enable value)) := by
  ext a b : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective b
  obtain ⟨y,rfl⟩ := (basis (width q m lower)).surjective a
  rw [OwfCommit.NativeResponseSectors.multiply_insert,bank_at,copy,ReversibleTransducerLogic.entry,copy_bits]
  simp only [ProverResponseLaw.insert,bank_at,(basis (width q m lower)).injective.eq_iff]

private def prepare (q m lower : ℕ) : Word (width q m lower) :=
  padWord (dispatcherWidth q m) (checker m lower) ++ copy q m lower

def word (q m lower : ℕ) : Word (width q m lower) :=
  prepare q m lower ++ onRight (checkerWidth m lower) (ValidatedAdaptiveWord.word q m) ++
    backward (prepare q m lower)

attribute [local irreducible] DeclaredWidthValidator.graph LiteralPathCircuit.compile
  ValidatedAdaptiveWord.word GateStream.decode
set_option maxHeartbeats 350000

private theorem prepared {q m : ℕ} (lower : ℕ) (present data : Bits m) :
    run (prepare q m lower) * ProverResponseLaw.insert (inputBank q lower present data) =
      ProverResponseLaw.insert (bank q lower present data data (decision lower present data) (decision lower present data)) := by
  rw [prepare,run_append,Matrix.mul_assoc,inputBank,val_entry,copied]
  simp only [zeros,Bool.false_xor]

/-- The choice on the retained width is computed by the word. The original
presence and data lanes remain available when the checker is reversed. -/
theorem executes {q m : ℕ} (lower : ℕ) (present data : Bits m) (U : Operator (2^q))
    (action : let flag := decision lower present data
      let E := ProverResponseLaw.insert (ValidatedAdaptiveWord.bank q data flag)
      run (ValidatedAdaptiveWord.word q m) * E = E * U) :
    let I := ProverResponseLaw.insert (inputBank q lower present data)
    run (word q m lower) * I = I * U := by
  dsimp only at action ⊢
  let flag := decision lower present data
  let E := ProverResponseLaw.insert (bank q lower present data data flag flag)
  have dispatched : run (onRight (checkerWidth m lower) (ValidatedAdaptiveWord.word q m)) * E = E * U := by
    change _ * ProverResponseLaw.insert (bank q lower present data data flag flag) = _
    have law := onRight_column (ValidatedAdaptiveWord.word q m) (checkedBits lower present data flag)
    rw [bank,← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,law,Matrix.mul_assoc,action,
      ← Matrix.mul_assoc,OwfCommit.NPLocalResponse.insert_comp]
    rfl
  have restored : run (backward (prepare q m lower)) * E = ProverResponseLaw.insert (inputBank q lower present data) := by
    change _ * ProverResponseLaw.insert (bank q lower present data data (decision lower present data) (decision lower present data)) = _
    rw [← prepared lower present data,run_backward,← Matrix.mul_assoc]
    have gram : (run (prepare q m lower))ᴴ * run (prepare q m lower) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (run_unitary _))
    rw [gram,Matrix.one_mul]
  rw [word,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,prepared,dispatched,← Matrix.mul_assoc,restored]

open LiteralPathCircuitSemantics (listPresent listData)

def rawBank (q m lower : ℕ) (raw : Message) := inputBank q lower (listPresent m raw) (listData m raw)

theorem rejected {q m lower : ℕ} {raw : Message} (no : NativeGateValidation.accepts m lower raw = false) :
    run (word q m lower) * ProverResponseLaw.insert (rawBank q m lower raw) =
      ProverResponseLaw.insert (rawBank q m lower raw) := by
  let E := ProverResponseLaw.insert (ValidatedAdaptiveWord.bank q (listData m raw)
    (NativeGateValidation.accepts m lower raw))
  have checked : run (ValidatedAdaptiveWord.word q m) * E = E * (1 : Operator (2^q)) := by
    dsimp only [E]
    rw [no,ValidatedAdaptiveWord.rejected,Matrix.mul_one]
  simpa only [rawBank,Matrix.mul_one] using executes lower (listPresent m raw) (listData m raw) 1 checked

private theorem listData_bytes (m : ℕ) (raw : Message) : listData m raw = AdaptiveGatePayload.bytes m raw := by rfl

theorem accepted {m lower : ℕ} {raw : Message} {b : GateStream.Block}
    (ok : GateStream.decode raw = some b) (fits : raw.length ≤ m)
    (lo : lower ≤ b.qubits) (s : ℕ) :
    let I := ProverResponseLaw.insert (rawBank (b.qubits+s) m lower raw)
    run (word (b.qubits+s) m lower) * I = I * run (padWord s b.forward) := by
  have cap := GateStream.decode_size ok
  have hi : b.qubits ≤ m := by unfold GateStream.Block.size at cap; omega
  have yes : decision lower (listPresent m raw) (listData m raw) = true :=
    (NativeGateValidation.accepts_iff fits).mpr ⟨b,ok,lo,hi⟩
  let q := b.qubits+s
  let U := run (padWord s b.forward)
  let uses (data : Bits m) (accept : Bool) : Prop :=
    let E := ProverResponseLaw.insert (ValidatedAdaptiveWord.bank q data accept)
    run (ValidatedAdaptiveWord.word q m) * E = E * U
  have runAccepted : uses (AdaptiveGatePayload.bytes m raw) true :=
    ValidatedAdaptiveWord.accepted (m := m) ok s fits
  have runDecision : uses (listData m raw) (decision lower (listPresent m raw) (listData m raw)) := by
    rw [yes,listData_bytes]
    exact runAccepted
  exact executes (q := q) lower (listPresent m raw) (listData m raw) U runDecision

theorem acceptedAt {q m lower : ℕ} {raw : Message} {b : GateStream.Block}
    (ok : GateStream.decode raw = some b) (fits : raw.length ≤ m)
    (lo : lower ≤ b.qubits) (room : b.qubits ≤ q) :
    let E := ProverResponseLaw.insert (rawBank q m lower raw)
    ∃ code : Word q, GateStreamPadding.interpretAt GateStream.Block.forward q raw = some code ∧
      run (word q m lower) * E = E * run code := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le room
  exact ⟨_,GateStreamPadding.interpretAt_forward_add ok s,accepted ok fits lo s⟩

open SharedOpeningProgram (Hardware)
open GateStreamPaddingOpening (load Loaded)

theorem native_rejected (H : Hardware) (n d : ℕ) (query : Message) (bad : load H n d query = none) :
    let m := H.gates.fuel n
    let lower := NativeGateValidation.minimum m d
    let E := ProverResponseLaw.insert (rawBank m m lower (NativeGateValidation.output H n query))
    run (word m m lower) * E = E := by
  have check := NativeGateValidation.native_all_dimensions H n d query
  dsimp only at check
  exact rejected (check.trans (congrArg Option.isSome bad))

theorem native_accepted (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d}
    (loaded : load H n d query = some L) :
    let m := H.gates.fuel n
    let lower := NativeGateValidation.minimum m d
    let E := ProverResponseLaw.insert (rawBank m m lower (NativeGateValidation.output H n query))
    ∃ code : Word m,
      GateStreamPadding.interpretAt GateStream.Block.forward m (NativeGateValidation.output H n query) = some code ∧
      run (word m m lower) * E = E * run code := by
  obtain ⟨ran,ok⟩ := GateStreamPaddingOpening.load_some H n d query loaded
  have space := GateStreamPaddingOpening.loaded_width_le H n d query loaded
  have fit := NativeGateValidation.output_fits H n query
  have raw : NativeGateValidation.output H n query = L.result.output := by simp [NativeGateValidation.output,ran]
  have minimum : NativeGateValidation.minimum (H.gates.fuel n) d ≤ L.block.qubits := by
    simpa only [NativeGateValidation.minimum,ite_eq_left L.dim] using L.fit
  have decoded : GateStream.decode (NativeGateValidation.output H n query) = some L.block := by
    rw [raw]
    exact ok
  exact acceptedAt decoded fit minimum space

end

theorem word_length (q m lower : ℕ) : (word q m lower).length ≤
    2*((checker m lower).length+10*(m+1))+(ValidatedAdaptiveWord.word q m).length := by
  have lengthRight {r : ℕ} (p : ℕ) (L : Word r) : (onRight p L).length = L.length := by simp [onRight]
  have copied := copy_bound q m lower
  simp only [word,List.length_append,backward,List.length_map,List.length_reverse,prepare,
    CHVStartupWirePadding.padWord_length,lengthRight]
  omega
end OwfCommit.NativeGateDispatch
