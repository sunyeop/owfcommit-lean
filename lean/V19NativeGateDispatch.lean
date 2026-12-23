import V19NativeGateValidation
import V19CHVStartupRoutingWires

/-! The shared validation and dispatch word keeps the original presence and
data lanes. It prepares and erases its own controlled-dispatch bank. -/
namespace OwfCommit.V19NativeGateDispatch

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19CHVStartupWirePadding (padWord pairBasis)
open V19CHVStartupRoutingWires (renameWord)
open V19OpeningControlledGate (Word)
open V19ReversibleTransducerLogic (Layout Test)
open V19AdaptivePhysicalStream (zeros)
open V19DeclaredWidthValidator (graph)

open private OwfCommit.V19CHVStartupRoutingWires.renameBits
  OwfCommit.V19CHVStartupRoutingWires.renameBasis OwfCommit.V19CHVStartupRoutingWires.renameBasis_apply
  OwfCommit.V19CHVStartupRoutingWires.run_rename_entry from V19CHVStartupRoutingWires
open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from NativeResponseSectors
open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse
open private OwfCommit.V19GatePayloadHeaderExecution.source from V19GatePayloadHeaderExecution
open private OwfCommit.V19ReversibleTransducerSchedule.inputWire OwfCommit.V19ReversibleTransducerSchedule.outputWire
  OwfCommit.V19ReversibleTransducerSchedule.start_input OwfCommit.V19ReversibleTransducerSchedule.start_output
  from V19ReversibleTransducerSchedule

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev checkerWidth (m lower : ℕ) := V19LiteralPathCircuit.qubits (m := m) (graph m lower)
abbrev payloadWidth (q m : ℕ) := V19GatePayloadHeaderExecution.total q m
abbrev dispatcherWidth (q m : ℕ) := payloadWidth q m+2
abbrev width (q m lower : ℕ) := checkerWidth m lower+dispatcherWidth q m

abbrev checker (m lower : ℕ) : Word (checkerWidth m lower) :=
  V19LiteralPathCircuit.compile (m := m) (graph m lower) (V19DeclaredWidthValidator.start m) V19DeclaredWidthValidator.finish

def decision {m : ℕ} (lower : ℕ) (present data : Bits m) : Bool :=
  V19LiteralPathCircuit.accepts (graph m lower) (V19DeclaredWidthValidator.start m) V19DeclaredWidthValidator.finish present data

private def checkedBits {m : ℕ} (lower : ℕ) (present data : Bits m) (v : Bool) : Bits (checkerWidth m lower) :=
  V19LiteralPathCircuit.registers (graph m lower) present data (fun _ => v)

private def prepend {p r : ℕ} (left : Bits p) : Fin (2^r) ↪ Fin (2^(p+r)) where
  toFun i := pairBasis p r (basis p left,i)
  inj' := fun _ _ eq => congrArg Prod.snd ((pairBasis p r).injective eq)

private def dispatchBits {q m : ℕ} (x : Bits q) (copied : Bits m) (enabled : Bool) : Bits (dispatcherWidth q m) :=
  V19OpeningNativeControl.bits enabled (V19GatePayloadHeaderExecution.cells x copied (zeros m))

private def combined {q m : ℕ} (lower : ℕ) (x : Bits q) (present data copied : Bits m)
    (value enabled : Bool) : Bits (width q m lower) :=
  Fin.append (checkedBits lower present data value) (dispatchBits x copied enabled)

def bank {m : ℕ} (q lower : ℕ) (present data copied : Bits m) (value enabled : Bool) :=
  (V19ValidatedAdaptiveWord.bank q copied enabled).trans (prepend (checkedBits lower present data value))

def inputBank {m : ℕ} (q lower : ℕ) (present data : Bits m) :=
  bank q lower present data (zeros m) false false

private theorem bank_at {q m : ℕ} (lower : ℕ) (x : Bits q) (present data copied : Bits m) (value enabled : Bool) :
    bank q lower present data copied value enabled (basis q x) = basis _ (combined lower x present data copied value enabled) := by
  simp only [bank,Function.Embedding.trans_apply,V19ValidatedAdaptiveWord.bank,V19GatePayloadHeaderExecution.stored_at,
    V19OpeningNativeControl.encoding_at,prepend,Function.Embedding.coeFn_mk,
    V19CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply,combined,dispatchBits]

private def exchange (p r : ℕ) : Fin (p+r) ≃ Fin (r+p) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin p) (Fin r)).trans finSumFinEquiv)

@[simp] private theorem exchange_left {p r : ℕ} (i : Fin p) : exchange p r (Fin.castAdd r i) = Fin.natAdd r i := by
  change exchange p r (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inr i)
  simp [exchange]

@[simp] private theorem exchange_right {p r : ℕ} (i : Fin r) : exchange p r (Fin.natAdd p i) = Fin.castAdd p i := by
  change exchange p r (finSumFinEquiv (.inr i)) = finSumFinEquiv (.inl i)
  simp [exchange]

private theorem exchange_basis (p r : ℕ) (j : Fin (2^r)) (i : Fin (2^p)) :
    OwfCommit.V19CHVStartupRoutingWires.renameBasis (exchange r p) (pairBasis r p (j,i)) = pairBasis p r (i,j) := by
  simp only [V19CHVStartupWirePadding.pairBasis_apply,OwfCommit.V19CHVStartupRoutingWires.renameBasis_apply]
  apply congrArg (basis (p+r))
  funext k
  obtain ⟨l,rfl⟩ := (exchange r p).surjective k
  simp only [OwfCommit.V19CHVStartupRoutingWires.renameBits,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) l <;> simp only [exchange_left,exchange_right,Fin.append_left,Fin.append_right]

private def onRight (p : ℕ) {r : ℕ} (code : Word r) : Word (p+r) := renameWord (exchange r p) (padWord p code)

private theorem onRight_entry {p r : ℕ} (code : Word r) (i j : Fin (2^p)) (x y : Fin (2^r)) :
    run (onRight p code) (pairBasis p r (i,x)) (pairBasis p r (j,y)) = if i = j then run code x y else 0 := by
  rw [← exchange_basis p r x i,← exchange_basis p r y j,onRight,
    OwfCommit.V19CHVStartupRoutingWires.run_rename_entry,V19CHVStartupWirePadding.run_pad_entry]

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
      (pairBasis _ _ (basis _ (checkedBits lower present data value),V19ValidatedAdaptiveWord.bank q copied enabled (basis q x))) = _
  rw [V19CHVStartupWirePadding.run_pad_entry]
  obtain ⟨bits,rfl⟩ := (basis (checkerWidth m lower)).surjective a
  have result := V19LiteralPathCircuit.run_entry (m := m) (graph m lower) (V19DeclaredWidthValidator.start m)
    V19DeclaredWidthValidator.finish present data (fun _ => value) bits
  change run (checker m lower) (basis _ bits) (basis _ (checkedBits lower present data value)) =
    (if bits = checkedBits lower present data (xor value (decision lower present data)) then 1 else 0) at result
  rw [result]
  simp only [ProverResponseLaw.insert,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,
    (pairBasis (checkerWidth m lower) (dispatcherWidth q m)).injective.eq_iff,Prod.mk.injEq,
    (basis (checkerWidth m lower)).injective.eq_iff]
  split <;> split <;> simp_all

end

private abbrev stateWidth (m lower : ℕ) := V19LiteralPathCircuit.width m (V19DeclaredWidthValidator.states m) (graph m lower)

private def checkerData (q m lower : ℕ) (i : Fin m) : Fin (width q m lower) :=
  Fin.castAdd (dispatcherWidth q m) (OwfCommit.V19ReversibleTransducerSchedule.inputWire (m+m)
    (stateWidth m lower) 1 (2*m+1) (V19LiteralPathCircuit.inputCoord m (.inr i)))

private def checkerValue (q m lower : ℕ) : Fin (width q m lower) :=
  Fin.castAdd (dispatcherWidth q m) (OwfCommit.V19ReversibleTransducerSchedule.outputWire (m+m)
    (stateWidth m lower) 1 (2*m+1) (0 : Fin 1))

private def dispatcherData (q m lower : ℕ) (i : Fin m) : Fin (width q m lower) :=
  Fin.natAdd (checkerWidth m lower) (V19OpeningNativeControl.dataWire (OwfCommit.V19GatePayloadHeaderExecution.source q m i))

private def dispatcherEnable (q m lower : ℕ) : Fin (width q m lower) :=
  Fin.natAdd (checkerWidth m lower) (V19OpeningNativeControl.enableWire (payloadWidth q m))

private def dispatcherSpare (q m lower : ℕ) : Fin (width q m lower) :=
  Fin.natAdd (checkerWidth m lower) (V19OpeningNativeControl.scratchWire (payloadWidth q m))

@[simp] private theorem checkerData_val (q m lower : ℕ) (i : Fin m) :
    (checkerData q m lower i).val = m+i.val := rfl

@[simp] private theorem checkerValue_val (q m lower : ℕ) :
    (checkerValue q m lower).val = (m+m)+(2*m+1+1)*stateWidth m lower := by
  simp only [checkerValue,OwfCommit.V19ReversibleTransducerSchedule.outputWire,Fin.val_castAdd,
    Function.Embedding.coeFn_mk,Fin.val_zero,Nat.add_zero]

private abbrev rawOffset (q m : ℕ) := V19OpcodeBoundariesPhysical.width q m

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
    (by intro i; apply ne_val; simp only [dispatcherData_val,dispatcherEnable_val,payloadWidth,V19GatePayloadHeaderExecution.total,rawOffset]; have hi := i.isLt; omega)

private theorem read_low (q m lower : ℕ) (i : Fin (m+1)) : (readWires q m lower i).val < checkerWidth m lower := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [readWires,withLast_right,withLast_left]
  · exact (OwfCommit.V19ReversibleTransducerSchedule.outputWire (m+m) (stateWidth m lower) 1 (2*m+1) 0).isLt
  · exact (OwfCommit.V19ReversibleTransducerSchedule.inputWire (m+m) (stateWidth m lower) 1 (2*m+1)
      (V19LiteralPathCircuit.inputCoord m (.inr j))).isLt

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
    · simp only [writeWires,withLast_left,dispatcherData_val,dispatcherSpare_val,payloadWidth,V19GatePayloadHeaderExecution.total,rawOffset]
      have h := j.isLt
      omega

private def copyTests {m : ℕ} (j : Fin (m+1)) : List (Test (m+1)) := [⟨[(j,true)],by simp⟩]

private def copy (q m lower : ℕ) : Word (width q m lower) := V19ReversibleTransducerLogic.word (wires q m lower) copyTests

private theorem copy_eval {m : ℕ} (j : Fin (m+1)) (s : Bits (m+1)) :
    V19ReversibleTransducerLogic.eval (copyTests j) s = s j := by
  cases e : s j <;> simp [copyTests,V19ReversibleTransducerLogic.eval,Test.eval,e]

private theorem copy_bound (q m lower : ℕ) : (copy q m lower).length ≤ 10*(m+1) := by
  have law := V19ReversibleTransducerLogic.word_length (wires q m lower) copyTests 1
    (by intro j u h; simp [copyTests] at h; subst u; exact le_rfl)
  simpa [copy,copyTests] using law

private theorem read_data {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) (i : Fin m) :
    combined lower x present data raw v e (checkerData q m lower i) = data i := by
  simp only [combined,checkerData,Fin.append_left,checkedBits,V19LiteralPathCircuit.registers,
    OwfCommit.V19ReversibleTransducerSchedule.start_input,V19LiteralPathCircuit.inputBits_at,Sum.elim_inr]

private theorem read_value {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) :
    combined lower x present data raw v e (checkerValue q m lower) = v := by
  simp only [combined,checkerValue,Fin.append_left,checkedBits,V19LiteralPathCircuit.registers,
    OwfCommit.V19ReversibleTransducerSchedule.start_output]

private theorem write_data {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) (i : Fin m) :
    combined lower x present data raw v e (dispatcherData q m lower i) = raw i := by
  simp only [combined,dispatcherData,Fin.append_right,dispatchBits,V19OpeningNativeControl.bits_data,
    V19GatePayloadHeaderExecution.cells,OwfCommit.V19GatePayloadHeaderExecution.source,Fin.append_left]

private theorem write_value {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) :
    combined lower x present data raw v e (dispatcherEnable q m lower) = e := by
  simp only [combined,dispatcherEnable,Fin.append_right,dispatchBits,V19OpeningNativeControl.bits_enable]

private theorem sameOutside {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw raw' : Bits m) (v e e' : Bool)
    (i : Fin (width q m lower)) (outside : ∀ j, i ≠ writeWires q m lower j) :
    combined lower x present data raw v e i = combined lower x present data raw' v e' i := by
  revert outside
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro; simp only [combined,Fin.append_left]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · intro; simp only [combined,Fin.append_right,dispatchBits,V19OpeningNativeControl.bits_data,
          V19GatePayloadHeaderExecution.cells,Fin.append_left]
      · refine Fin.addCases (fun s => ?_) (fun s => ?_) l
        · intro outside
          have same : writeWires q m lower s.castSucc = dispatcherData q m lower s := withLast_left _
          exact (outside s.castSucc same.symm).elim
        · intro; simp only [combined,Fin.append_right,dispatchBits,V19OpeningNativeControl.bits_data,
            V19GatePayloadHeaderExecution.cells]
    · fin_cases k
      · intro outside
        have same : writeWires q m lower (Fin.last m) = dispatcherEnable q m lower := withLast_right
        exact (outside (Fin.last m) same.symm).elim
      · intro
        simp only [combined,Fin.append_right]
        change dispatchBits x raw e (V19OpeningNativeControl.scratchWire (payloadWidth q m)) =
          dispatchBits x raw' e' (V19OpeningNativeControl.scratchWire (payloadWidth q m))
        simp only [dispatchBits,V19OpeningNativeControl.bits_scratch]

private theorem copy_bits {q m : ℕ} (lower : ℕ) (x : Bits q) (present data raw : Bits m) (v e : Bool) :
    V19ReversibleTransducerLogic.apply (wires q m lower) copyTests (combined lower x present data raw v e) =
      combined lower x present data (fun i => xor (raw i) (data i)) v (xor e v) := by
  funext a
  by_cases selected : ∃ j, a = writeWires q m lower j
  · obtain ⟨j,rfl⟩ := selected
    change V19ReversibleTransducerLogic.apply (wires q m lower) copyTests (combined lower x present data raw v e)
      ((wires q m lower).output j) = _
    rw [V19ReversibleTransducerLogic.apply_output,copy_eval]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [wires,writeWires,readWires,withLast_right,V19ReversibleTransducerLogic.read,read_value,write_value]
    · simp only [wires,writeWires,readWires,withLast_left,V19ReversibleTransducerLogic.read,read_data,write_data]
  · have outside : ∀ j, a ≠ writeWires q m lower j := fun j h => selected ⟨j,h⟩
    rw [V19ReversibleTransducerLogic.apply_other _ _ _ _ outside]
    exact sameOutside lower x present data raw _ v e _ a outside

noncomputable section

private theorem copied {q m : ℕ} (lower : ℕ) (present data raw : Bits m) (value enable : Bool) :
    run (copy q m lower) * ProverResponseLaw.insert (bank q lower present data raw value enable) =
      ProverResponseLaw.insert (bank q lower present data (fun i => xor (raw i) (data i)) value (xor enable value)) := by
  ext a b : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective b
  obtain ⟨y,rfl⟩ := (basis (width q m lower)).surjective a
  rw [OwfCommit.NativeResponseSectors.multiply_insert,bank_at,copy,V19ReversibleTransducerLogic.entry,copy_bits]
  simp only [ProverResponseLaw.insert,bank_at,(basis (width q m lower)).injective.eq_iff]

private def prepare (q m lower : ℕ) : Word (width q m lower) :=
  padWord (dispatcherWidth q m) (checker m lower) ++ copy q m lower

def word (q m lower : ℕ) : Word (width q m lower) :=
  prepare q m lower ++ onRight (checkerWidth m lower) (V19ValidatedAdaptiveWord.word q m) ++
    backward (prepare q m lower)

attribute [local irreducible] V19DeclaredWidthValidator.graph V19LiteralPathCircuit.compile
  V19ValidatedAdaptiveWord.word V19GateStream.decode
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
      let E := ProverResponseLaw.insert (V19ValidatedAdaptiveWord.bank q data flag)
      run (V19ValidatedAdaptiveWord.word q m) * E = E * U) :
    let I := ProverResponseLaw.insert (inputBank q lower present data)
    run (word q m lower) * I = I * U := by
  dsimp only at action ⊢
  let flag := decision lower present data
  let E := ProverResponseLaw.insert (bank q lower present data data flag flag)
  have dispatched : run (onRight (checkerWidth m lower) (V19ValidatedAdaptiveWord.word q m)) * E = E * U := by
    change _ * ProverResponseLaw.insert (bank q lower present data data flag flag) = _
    have law := onRight_column (V19ValidatedAdaptiveWord.word q m) (checkedBits lower present data flag)
    rw [bank,← OwfCommit.V19NPLocalResponse.insert_comp,← Matrix.mul_assoc,law,Matrix.mul_assoc,action,
      ← Matrix.mul_assoc,OwfCommit.V19NPLocalResponse.insert_comp]
    rfl
  have restored : run (backward (prepare q m lower)) * E = ProverResponseLaw.insert (inputBank q lower present data) := by
    change _ * ProverResponseLaw.insert (bank q lower present data data (decision lower present data) (decision lower present data)) = _
    rw [← prepared lower present data,run_backward,← Matrix.mul_assoc]
    have gram : (run (prepare q m lower))ᴴ * run (prepare q m lower) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (run_unitary _))
    rw [gram,Matrix.one_mul]
  rw [word,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,prepared,dispatched,← Matrix.mul_assoc,restored]

open V19LiteralPathCircuitSemantics (listPresent listData)

def rawBank (q m lower : ℕ) (raw : Message) := inputBank q lower (listPresent m raw) (listData m raw)

theorem rejected {q m lower : ℕ} {raw : Message} (no : V19NativeGateValidation.accepts m lower raw = false) :
    run (word q m lower) * ProverResponseLaw.insert (rawBank q m lower raw) =
      ProverResponseLaw.insert (rawBank q m lower raw) := by
  let E := ProverResponseLaw.insert (V19ValidatedAdaptiveWord.bank q (listData m raw)
    (V19NativeGateValidation.accepts m lower raw))
  have checked : run (V19ValidatedAdaptiveWord.word q m) * E = E * (1 : Operator (2^q)) := by
    dsimp only [E]
    rw [no,V19ValidatedAdaptiveWord.rejected,Matrix.mul_one]
  simpa only [rawBank,Matrix.mul_one] using executes lower (listPresent m raw) (listData m raw) 1 checked

private theorem listData_bytes (m : ℕ) (raw : Message) : listData m raw = V19AdaptiveGatePayload.bytes m raw := by rfl

theorem accepted {m lower : ℕ} {raw : Message} {b : V19GateStream.Block}
    (ok : V19GateStream.decode raw = some b) (fits : raw.length ≤ m)
    (lo : lower ≤ b.qubits) (s : ℕ) :
    let I := ProverResponseLaw.insert (rawBank (b.qubits+s) m lower raw)
    run (word (b.qubits+s) m lower) * I = I * run (padWord s b.forward) := by
  have cap := V19GateStream.decode_size ok
  have hi : b.qubits ≤ m := by unfold V19GateStream.Block.size at cap; omega
  have yes : decision lower (listPresent m raw) (listData m raw) = true :=
    (V19NativeGateValidation.accepts_iff fits).mpr ⟨b,ok,lo,hi⟩
  let q := b.qubits+s
  let U := run (padWord s b.forward)
  let uses (data : Bits m) (accept : Bool) : Prop :=
    let E := ProverResponseLaw.insert (V19ValidatedAdaptiveWord.bank q data accept)
    run (V19ValidatedAdaptiveWord.word q m) * E = E * U
  have runAccepted : uses (V19AdaptiveGatePayload.bytes m raw) true :=
    V19ValidatedAdaptiveWord.accepted (m := m) ok s fits
  have runDecision : uses (listData m raw) (decision lower (listPresent m raw) (listData m raw)) := by
    rw [yes,listData_bytes]
    exact runAccepted
  exact executes (q := q) lower (listPresent m raw) (listData m raw) U runDecision

theorem acceptedAt {q m lower : ℕ} {raw : Message} {b : V19GateStream.Block}
    (ok : V19GateStream.decode raw = some b) (fits : raw.length ≤ m)
    (lo : lower ≤ b.qubits) (room : b.qubits ≤ q) :
    let E := ProverResponseLaw.insert (rawBank q m lower raw)
    ∃ code : Word q, V19GateStreamPadding.interpretAt V19GateStream.Block.forward q raw = some code ∧
      run (word q m lower) * E = E * run code := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le room
  exact ⟨_,V19GateStreamPadding.interpretAt_forward_add ok s,accepted ok fits lo s⟩

open V19SharedOpeningProgram (Hardware)
open V19GateStreamPaddingOpening (load Loaded)

theorem native_rejected (H : Hardware) (n d : ℕ) (query : Message) (bad : load H n d query = none) :
    let m := H.gates.fuel n
    let lower := V19NativeGateValidation.minimum m d
    let E := ProverResponseLaw.insert (rawBank m m lower (V19NativeGateValidation.output H n query))
    run (word m m lower) * E = E := by
  have check := V19NativeGateValidation.native_all_dimensions H n d query
  dsimp only at check
  exact rejected (check.trans (congrArg Option.isSome bad))

theorem native_accepted (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d}
    (loaded : load H n d query = some L) :
    let m := H.gates.fuel n
    let lower := V19NativeGateValidation.minimum m d
    let E := ProverResponseLaw.insert (rawBank m m lower (V19NativeGateValidation.output H n query))
    ∃ code : Word m,
      V19GateStreamPadding.interpretAt V19GateStream.Block.forward m (V19NativeGateValidation.output H n query) = some code ∧
      run (word m m lower) * E = E * run code := by
  obtain ⟨ran,ok⟩ := V19GateStreamPaddingOpening.load_some H n d query loaded
  have space := V19GateStreamPaddingOpening.loaded_width_le H n d query loaded
  have fit := V19NativeGateValidation.output_fits H n query
  have raw : V19NativeGateValidation.output H n query = L.result.output := by simp [V19NativeGateValidation.output,ran]
  have minimum : V19NativeGateValidation.minimum (H.gates.fuel n) d ≤ L.block.qubits := by
    simpa only [V19NativeGateValidation.minimum,ite_eq_left L.dim] using L.fit
  have decoded : V19GateStream.decode (V19NativeGateValidation.output H n query) = some L.block := by
    rw [raw]
    exact ok
  exact acceptedAt decoded fit minimum space

end

theorem word_length (q m lower : ℕ) : (word q m lower).length ≤
    2*((checker m lower).length+10*(m+1))+(V19ValidatedAdaptiveWord.word q m).length := by
  have lengthRight {r : ℕ} (p : ℕ) (L : Word r) : (onRight p L).length = L.length := by simp [onRight]
  have copied := copy_bound q m lower
  simp only [word,List.length_append,backward,List.length_map,List.length_reverse,prepare,
    V19CHVStartupWirePadding.padWord_length,lengthRight]
  omega
end OwfCommit.V19NativeGateDispatch
