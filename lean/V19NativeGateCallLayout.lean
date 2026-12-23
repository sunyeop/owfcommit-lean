import V19InputSizedController
import V19GateResultStream
import V19NativeGateDispatch

/-! Route the clocked controller's reverse result directly to the
dispatcher input. The two original banks share no writable coordinates. -/
namespace OwfCommit.V19NativeGateCallLayout

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet V19UniformWordMachine
open V19ReversibleTransducer V19ReversibleTransducerIO
open V19ReversibleTransducerLogic (Layout)
open V19CHVStartupWirePadding (pairBasis padWord)
open V19NativeGateDispatch (rawBank)
open V19LiteralPathCircuitSemantics (listPresent listData)
open V19AdaptivePhysicalStream (zeros)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.V19ReversibleTransducerSchedule.outputWire OwfCommit.V19ReversibleTransducerSchedule.spare
  OwfCommit.V19ReversibleTransducerSchedule.start_output OwfCommit.V19ReversibleTransducerSchedule.output_spare
  OwfCommit.V19ReversibleTransducerSchedule.inputWire OwfCommit.V19ReversibleTransducerSchedule.start_input
  from V19ReversibleTransducerSchedule
open private OwfCommit.V19ReversibleTransducerIO.inputCoord from V19ReversibleTransducerIO
open private OwfCommit.V19ReversibleOWFReadout.readCell_valid from V19ReversibleOWFReadout
open private OwfCommit.V19NativeGateDispatch.combined OwfCommit.V19NativeGateDispatch.checkedBits
  OwfCommit.V19NativeGateDispatch.stateWidth OwfCommit.V19NativeGateDispatch.bank_at
  OwfCommit.V19NativeGateDispatch.prepend from V19NativeGateDispatch
open private OwfCommit.NativeResponseSectors.multiply_insert from NativeResponseSectors

local notation "combined" => OwfCommit.V19NativeGateDispatch.combined
local notation "checkedBits" => OwfCommit.V19NativeGateDispatch.checkedBits
local notation "stateWidth" => OwfCommit.V19NativeGateDispatch.stateWidth
local notation "bank_at" => OwfCommit.V19NativeGateDispatch.bank_at
local notation "prepend" => OwfCommit.V19NativeGateDispatch.prepend

abbrev cap (M : Machine) (n : ℕ) := M.fuel n + M.fuel n
abbrev capacity (M : Machine) (n : ℕ) := cap M n+1
abbrev controllerWidth (M : Machine) (n : ℕ) := qubits M.program (M.fuel n) (M.fuel n)
abbrev dispatcherWidth (M : Machine) (n q lower : ℕ) := V19NativeGateDispatch.width q (capacity M n) lower
abbrev total (M : Machine) (n q lower : ℕ) := controllerWidth M n + dispatcherWidth M n q lower

private abbrev stateBits (M : Machine) (n : ℕ) :=
  V19ReversibleTransducerStep.width M.program (cap M n)

private def leftEmb (a b : ℕ) : Fin a ↪ Fin (a+b) where
  toFun := Fin.castAdd b
  inj' := by
    intro _ _ e
    have h := congrArg (fun i : Fin (a+b) => i.val) e
    exact Fin.ext h

private def rightEmb (a b : ℕ) : Fin b ↪ Fin (a+b) where
  toFun := Fin.natAdd a
  inj' := by
    intro _ _ e
    have h := congrArg Fin.val e
    exact Fin.ext (Nat.add_left_cancel h)

private def resultWire (M : Machine) (n : ℕ) :
    Fin (resultWidth (cap M n)) ↪ Fin (controllerWidth M n) :=
  OwfCommit.V19ReversibleTransducerSchedule.outputWire (2*M.fuel n) (stateBits M n)
    (resultWidth (cap M n)) (M.fuel n)

private def ctrlSpare (M : Machine) (n : ℕ) : Fin (controllerWidth M n) :=
  OwfCommit.V19ReversibleTransducerSchedule.spare (2*M.fuel n) (stateBits M n)
    (resultWidth (cap M n)) (M.fuel n)

private theorem input_room (q m lower : ℕ) : 2*m ≤ V19NativeGateDispatch.width q m lower := by
  change _ ≤ V19ReversibleTransducerSchedule.size (m+m) (stateWidth m lower) 1 (2*m+1) + _
  unfold V19ReversibleTransducerSchedule.size
  omega

private def rawWire (q m lower : ℕ) :
    Fin (2*m) ↪ Fin (V19NativeGateDispatch.width q m lower) :=
  Fin.castLEEmb (input_room q m lower)

/-- Source is the original result register. The destination is precisely
the validator's presence and data input area. -/
def layout (M : Machine) (n q lower : ℕ) :
    Layout (total M n q lower) (resultWidth (cap M n)) (V19GateResultStream.bankWidth (cap M n)) where
  input := (resultWire M n).trans (leftEmb _ _)
  output := (rawWire q (capacity M n) lower).trans (rightEmb _ _)
  spare := leftEmb _ _ (ctrlSpare M n)
  input_ne_output i j eq := by
    have h := congrArg Fin.val eq
    change (resultWire M n i).val = controllerWidth M n+j.val at h
    have := (resultWire M n i).isLt
    omega
  input_ne_spare i eq :=
    OwfCommit.V19ReversibleTransducerSchedule.output_spare i ((leftEmb _ _).injective eq)
  output_ne_spare j eq := by
    have h := congrArg Fin.val eq
    change controllerWidth M n+j.val = (ctrlSpare M n).val at h
    have := (ctrlSpare M n).isLt
    omega

private theorem rawWire_read (q m lower : ℕ) (x : Bits q) (raw : Message) (i : Fin (2*m)) :
    combined lower x (listPresent m raw) (listData m raw) (zeros m) false false (rawWire q m lower i) =
      inputCode m raw i := by
  let j : Fin (m+m) := ⟨i.val,by have fit := i.isLt; omega⟩
  have wire : rawWire q m lower i = Fin.castAdd (V19NativeGateDispatch.dispatcherWidth q m)
      (OwfCommit.V19ReversibleTransducerSchedule.inputWire (m+m) (stateWidth m lower) 1 (2*m+1) j) :=
    Fin.ext rfl
  rw [wire]
  simp only [OwfCommit.V19NativeGateDispatch.combined,Fin.append_left,
    OwfCommit.V19NativeGateDispatch.checkedBits,V19LiteralPathCircuit.registers,
    OwfCommit.V19ReversibleTransducerSchedule.start_input]
  unfold V19LiteralPathCircuit.inputBits inputCode
  have align : (V19LiteralPathCircuit.inputCoord m).symm j =
      (OwfCommit.V19ReversibleTransducerIO.inputCoord m).symm i := by
    apply (V19LiteralPathCircuit.inputCoord m).injective
    rw [Equiv.apply_symm_apply]
    have h := (OwfCommit.V19ReversibleTransducerIO.inputCoord m).apply_symm_apply i
    apply Fin.ext
    exact (congrArg Fin.val h).symm
  rw [Function.comp_apply,align]
  rcases (OwfCommit.V19ReversibleTransducerIO.inputCoord m).symm i with k | k
  · exact (OwfCommit.V19ReversibleOWFReadout.readCell_valid raw k.val).symm
  · change (raw[k.val]?).getD false = V19ReversibleTransducerStep.readCell raw k.val true
    unfold V19ReversibleTransducerStep.readCell
    cases raw[k.val]? <;> rfl

private theorem rawWire_outside (q m lower : ℕ) (x : Bits q) (raw : Message)
    (i : Fin (V19NativeGateDispatch.width q m lower)) (outside : 2*m ≤ i.val) :
    combined lower x (listPresent m [] : Bits m) (listData m []) (zeros m) false false i =
      combined lower x (listPresent m raw) (listData m raw) (zeros m) false false i := by
  revert outside
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro outside
    change 2*m ≤ j.val at outside
    have h : ¬ j.val < m+m := by omega
    simp only [OwfCommit.V19NativeGateDispatch.combined,Fin.append_left,
      OwfCommit.V19NativeGateDispatch.checkedBits,V19LiteralPathCircuit.registers,
      V19ReversibleTransducerSchedule.initialBits,dite_eq_right h]
  · intro
    simp only [OwfCommit.V19NativeGateDispatch.combined,Fin.append_right]

def ready (M : Machine) (n : ℕ) (query : Message) : Bits (controllerWidth M n) :=
  registers M.program (M.fuel n) (M.fuel n) (V19InputSizedController.queryPrefix M n query)
    (resultCode (cap M n) (M.run n query))

def blank (M : Machine) (n : ℕ) (query : Message) : Bits (controllerWidth M n) :=
  registers M.program (M.fuel n) (M.fuel n) (V19InputSizedController.queryPrefix M n query) (zeros _)

private theorem read_result (M : Machine) (n q lower : ℕ) (query : Message) (right : Bits (dispatcherWidth M n q lower)) :
    V19ReversibleTransducerLogic.read (layout M n q lower) (Fin.append (ready M n query) right) =
      resultCode (cap M n) (M.run n query) := by
  funext i
  change Fin.append (ready M n query) right (Fin.castAdd _ (resultWire M n i)) = _
  rw [Fin.append_left]
  exact OwfCommit.V19ReversibleTransducerSchedule.start_output _ _ _

private abbrev rawBits (M : Machine) (n q lower : ℕ) (raw : Message) (x : Bits q) :
    Bits (dispatcherWidth M n q lower) :=
  combined lower x (listPresent (capacity M n) raw) (listData (capacity M n) raw) (zeros _) false false

noncomputable section
open scoped Classical

def bank (M : Machine) (n q lower : ℕ) (regs : Bits (controllerWidth M n)) (raw : Message) :
    Fin (2^q) ↪ Fin (2^total M n q lower) :=
  (rawBank q (capacity M n) lower raw).trans (prepend regs)

private theorem bank_basis (M : Machine) (n q lower : ℕ) (regs : Bits (controllerWidth M n))
    (raw : Message) (x : Bits q) :
    bank M n q lower regs raw (basis q x) = basis _ (Fin.append regs (rawBits M n q lower raw x)) := by
  have h := bank_at lower x (listPresent (capacity M n) raw) (listData (capacity M n) raw)
    (zeros (capacity M n)) false false
  change pairBasis (controllerWidth M n) (dispatcherWidth M n q lower)
    (basis _ regs,rawBank q (capacity M n) lower raw (basis q x)) = _
  change rawBank q (capacity M n) lower raw (basis q x) = _ at h
  rw [h,V19CHVStartupWirePadding.pairBasis_apply]
  simp

private def view (M : Machine) (n q lower : ℕ) (regs : Bits (controllerWidth M n))
    (raw : Message) (x : Bits q) := Fin.append regs (rawBits M n q lower raw x)

private theorem copy_view (M : Machine) (n q lower : ℕ) (query : Message) (x : Bits q) :
    V19GateResultStream.copy (cap M n) (layout M n q lower) (M.run n query)
      (view M n q lower (ready M n query) [] x) =
    view M n q lower (ready M n query) (V19GateResultStream.emitted (M.run n query)) x := by
  funext i
  by_cases chosen : ∃ j, (layout M n q lower).output j = i
  · obtain ⟨j,rfl⟩ := chosen
    rw [V19GateResultStream.copy_out]
    change xor (Fin.append (ready M n query) (rawBits M n q lower [] x)
      (Fin.natAdd _ (rawWire q (capacity M n) lower j))) _ =
        Fin.append (ready M n query) (rawBits M n q lower (V19GateResultStream.emitted (M.run n query)) x)
          (Fin.natAdd _ (rawWire q (capacity M n) lower j))
    rw [Fin.append_right,Fin.append_right]
    dsimp only [rawBits]
    rw [rawWire_read,rawWire_read]
    have zero : inputCode (capacity M n) [] = fun _ => false := by
      funext j
      unfold inputCode
      cases (OwfCommit.V19ReversibleTransducerIO.inputCoord (capacity M n)).symm j <;> rfl
    rw [zero,Bool.false_xor]
    rfl
  · have no (j : Fin (V19GateResultStream.bankWidth (cap M n))) : i ≠ (layout M n q lower).output j :=
      fun eq => chosen ⟨j,eq.symm⟩
    rw [V19GateResultStream.copy_other _ _ _ _ _ no]
    revert no
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · intro
      simp only [view,Fin.append_left]
    · intro no
      simp only [view,Fin.append_right]
      apply rawWire_outside
      by_contra! inside
      exact no ⟨a.val,inside⟩ (Fin.ext rfl)

theorem emitted_fits (M : Machine) (n : ℕ) (query : Message) :
    (V19GateResultStream.emitted (M.run n query)).length ≤ cap M n := by
  cases h : M.run n query with
  | none => exact Nat.zero_le _
  | some r => exact ((M.run_bounds h).1.trans (M.run_bounds h).2).trans (Nat.le_add_right _ _)

/-- Run the stream preparation directly into the dispatcher's blank
input coordinates while retaining the controller's result. -/
theorem streams (M : Machine) (n q lower : ℕ) (query : Message) :
    run (V19GateResultStream.word (cap M n) (layout M n q lower)) *
      ProverResponseLaw.insert (bank M n q lower (ready M n query) []) =
        ProverResponseLaw.insert (bank M n q lower (ready M n query) (V19GateResultStream.emitted (M.run n query))) := by
  ext a i : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  obtain ⟨y,rfl⟩ := (basis (total M n q lower)).surjective a
  rw [OwfCommit.NativeResponseSectors.multiply_insert,bank_basis]
  have load := read_result M n q lower query (rawBits M n q lower [] x)
  rw [V19GateResultStream.word_entry _ _ _ (emitted_fits M n query) _ _ load]
  change (if y = V19GateResultStream.copy _ _ _ (view M n q lower (ready M n query) [] x) then 1 else 0) = _
  rw [copy_view]
  simp only [ProverResponseLaw.insert,bank_basis,(basis (total M n q lower)).injective.eq_iff,view]

end
end OwfCommit.V19NativeGateCallLayout
