import V19GateResultStream
import V19InputSizedController
import V19CHVStartupRoutingWires

/-! Run the actual input-sized table, copy its chronological output to a
leading register, and remove its temporary reverse result. -/
namespace OwfCommit.V19GateResultStreamController

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet V19UniformWordMachine
open V19ReversibleTransducer (qubits registers)
open V19ReversibleTransducerIO (inputCode resultWidth resultCode resultCode_timeout)
open V19ReversibleTransducerLogic (Layout)
open V19CHVStartupWirePadding (padWord pairBasis)
open V19CHVStartupRoutingWires (renameWord)
open V19OpeningControlledGate (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

open private OwfCommit.V19CHVStartupRoutingWires.renameBits OwfCommit.V19CHVStartupRoutingWires.renameBits_at
  OwfCommit.V19CHVStartupRoutingWires.renameBasis OwfCommit.V19CHVStartupRoutingWires.renameBasis_apply
  OwfCommit.V19CHVStartupRoutingWires.run_rename_entry from V19CHVStartupRoutingWires
open private OwfCommit.V19ReversibleTransducerSchedule.outputWire OwfCommit.V19ReversibleTransducerSchedule.spare
  OwfCommit.V19ReversibleTransducerSchedule.start_output OwfCommit.V19ReversibleTransducerSchedule.output_spare
  from V19ReversibleTransducerSchedule

abbrev capacity (M : Machine) (n : ℕ) : ℕ := M.fuel n+M.fuel n
abbrev bankWidth (M : Machine) (n : ℕ) : ℕ := V19GateResultStream.bankWidth (capacity M n)
abbrev bodyWidth (M : Machine) (n : ℕ) : ℕ := qubits M.program (M.fuel n) (M.fuel n)
abbrev width (M : Machine) (n : ℕ) : ℕ := bankWidth M n+bodyWidth M n

private def swapWires (q r : ℕ) : Fin (q+r) ≃ Fin (r+q) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q) (Fin r)).trans finSumFinEquiv)

private theorem swap_left (q r : ℕ) (i : Fin q) :
    swapWires q r (Fin.castAdd r i) = Fin.natAdd r i := by
  change swapWires q r (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inr i)
  simp [swapWires]

private theorem swap_right (q r : ℕ) (i : Fin r) :
    swapWires q r (Fin.natAdd q i) = Fin.castAdd q i := by
  change swapWires q r (finSumFinEquiv (.inr i)) = finSumFinEquiv (.inl i)
  simp [swapWires]

private theorem swapped_bits {q r : ℕ} (x : Bits q) (y : Bits r) :
    OwfCommit.V19CHVStartupRoutingWires.renameBits (swapWires q r) (Fin.append x y) = Fin.append y x := by
  funext k
  obtain ⟨i,rfl⟩ := (swapWires q r).surjective k
  rw [OwfCommit.V19CHVStartupRoutingWires.renameBits_at]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [swap_left,Fin.append_left,Fin.append_right]
  · rw [swap_right,Fin.append_right,Fin.append_left]

private def prefixWord {q : ℕ} (r : ℕ) (ops : Word q) : Word (r+q) :=
  renameWord (swapWires q r) (padWord r ops)

private def resultWire (M : Machine) (n : ℕ) :
    Fin (resultWidth (capacity M n)) ↪ Fin (bodyWidth M n) :=
  OwfCommit.V19ReversibleTransducerSchedule.outputWire (2*M.fuel n)
    (V19ReversibleTransducerStep.width M.program (capacity M n))
    (resultWidth (capacity M n)) (M.fuel n)

private def spareWire (M : Machine) (n : ℕ) : Fin (bodyWidth M n) :=
  OwfCommit.V19ReversibleTransducerSchedule.spare (2*M.fuel n)
    (V19ReversibleTransducerStep.width M.program (capacity M n))
    (resultWidth (capacity M n)) (M.fuel n)

private theorem separated {q r : ℕ} (i : Fin q) (j : Fin r) :
    Fin.natAdd r i ≠ Fin.castAdd q j := by
  intro h
  have eq := congrArg Fin.val h
  change r+i.val = j.val at eq
  omega

/-- Leading presence and data banks are the destination. The original
table register supplies both the input bits and its borrowed wire. -/
def layout (M : Machine) (n : ℕ) : Layout (width M n) (resultWidth (capacity M n)) (bankWidth M n) where
  input := (resultWire M n).trans
    ⟨Fin.natAdd (bankWidth M n),fun _ _ h =>
      Fin.ext (Nat.add_left_cancel (congrArg (fun j : Fin (width M n) => j.val) h))⟩
  output := ⟨Fin.castAdd (bodyWidth M n),fun _ _ h =>
    Fin.ext (congrArg (fun j : Fin (width M n) => j.val) h)⟩
  spare := Fin.natAdd (bankWidth M n) (spareWire M n)
  input_ne_output i j := separated (resultWire M n i) j
  input_ne_spare i h := by
    have value := congrArg Fin.val h
    change bankWidth M n+(resultWire M n i).val = bankWidth M n+(spareWire M n).val at value
    exact OwfCommit.V19ReversibleTransducerSchedule.output_spare i (Fin.ext (Nat.add_left_cancel value))
  output_ne_spare j := (separated (spareWire M n) j).symm

private def call (M : Machine) (n : ℕ) : Word (width M n) :=
  prefixWord (bankWidth M n) (V19InputSizedController.word M n)

private def inverseWord {q : ℕ} (w : Word q) : Word q := w.reverse.map fun step => (step.1,!step.2)

def word (M : Machine) (n : ℕ) : Word (width M n) :=
  call M n ++ V19GateResultStream.word (capacity M n) (layout M n) ++ inverseWord (call M n)

private theorem word_eq (M : Machine) (n : ℕ) :
    word M n = call M n ++ V19GateResultStream.word (capacity M n) (layout M n) ++ backward (call M n) := rfl

theorem word_length (M : Machine) (n : ℕ) :
    (word M n).length ≤ 2*(V19InputSizedController.word M n).length +
      70*(2*(capacity M n+1)*(capacity M n+1)) := by
  rw [word_eq,V19ReversibleTransducerUncompute.uncompute_length,call,prefixWord,
    V19CHVStartupRoutingWires.renameWord_length,V19CHVStartupWirePadding.padWord_length]
  exact Nat.add_le_add_left (V19GateResultStream.word_length (capacity M n) (layout M n)) _

private def staged (M : Machine) (n : ℕ) (query : Message)
    (chrono : Bits (bankWidth M n)) (r : Option Result) : Bits (width M n) :=
  Fin.append chrono (registers M.program (M.fuel n) (M.fuel n)
    (V19InputSizedController.queryPrefix M n query) (resultCode (capacity M n) r))

/-- The leading chronological bank can already contain arbitrary bits.
The original table result and workspace are initially zero. -/
def initial (M : Machine) (n : ℕ) (query : Message) (chrono : Bits (bankWidth M n)) : Bits (width M n) :=
  staged M n query chrono none

theorem initial_eq (M : Machine) (n : ℕ) (query : Message) (chrono : Bits (bankWidth M n)) :
    initial M n query chrono = Fin.append chrono
      (registers M.program (M.fuel n) (M.fuel n) (V19InputSizedController.queryPrefix M n query) (fun _ => false)) := rfl

def output (M : Machine) (n : ℕ) (query : Message) (chrono : Bits (bankWidth M n)) : Bits (bankWidth M n) :=
  fun j => xor (chrono j) (V19GateResultStream.forwardCode (capacity M n) (M.run n query) j)

@[simp] theorem output_blank (M : Machine) (n : ℕ) (query : Message) :
    output M n query (fun _ => false) = V19GateResultStream.forwardCode (capacity M n) (M.run n query) := by
  funext j
  exact Bool.false_xor _

private theorem result_loaded (M : Machine) (n : ℕ) (query : Message)
    (chrono : Bits (bankWidth M n)) (r : Option Result) :
    V19ReversibleTransducerLogic.read (layout M n) (staged M n query chrono r) = resultCode (capacity M n) r := by
  funext j
  change Fin.append chrono (registers M.program (M.fuel n) (M.fuel n)
    (V19InputSizedController.queryPrefix M n query) (resultCode (capacity M n) r))
      (Fin.natAdd (bankWidth M n) (resultWire M n j)) = _
  rw [Fin.append_right]
  exact OwfCommit.V19ReversibleTransducerSchedule.start_output (inputCode _ _) _ j

private theorem staged_copy (M : Machine) (n : ℕ) (query : Message) (chrono : Bits (bankWidth M n)) :
    V19GateResultStream.copy (capacity M n) (layout M n) (M.run n query)
      (staged M n query chrono (M.run n query)) =
      staged M n query (output M n query chrono) (M.run n query) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change V19GateResultStream.copy _ (layout M n) _ _ ((layout M n).output j) = _
    rw [V19GateResultStream.copy_out]
    change xor (Fin.append chrono _ (Fin.castAdd (bodyWidth M n) j)) _ =
      Fin.append (output M n query chrono) _ (Fin.castAdd (bodyWidth M n) j)
    rw [Fin.append_left,Fin.append_left]
    rfl
  · rw [V19GateResultStream.copy_other _ (layout M n) _ _ _ (separated j)]
    simp [staged]

private theorem split_bits {q r : ℕ} (a : Bits (q+r)) :
    ∃ x : Bits q, ∃ y : Bits r, Fin.append x y = a := by
  refine ⟨fun i => a (Fin.castAdd r i),fun i => a (Fin.natAdd q i),?_⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

private theorem append_eq {q r : ℕ} {x x' : Bits q} {y y' : Bits r} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro eq
    exact ⟨funext fun i => by simpa only [Fin.append_left] using congrFun eq (Fin.castAdd r i),
      funext fun j => by simpa only [Fin.append_right] using congrFun eq (Fin.natAdd q j)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

noncomputable section

private theorem swap_basis {q r : ℕ} (x : Bits q) (y : Bits r) :
    OwfCommit.V19CHVStartupRoutingWires.renameBasis (swapWires q r) (pairBasis q r (basis q x,basis r y)) =
      basis (r+q) (Fin.append y x) := by
  rw [V19CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    OwfCommit.V19CHVStartupRoutingWires.renameBasis_apply,swapped_bits]

private theorem prefix_entry {q r : ℕ} (ops : Word q) (x y : Bits q) (a b : Bits r) :
    run (prefixWord r ops) (basis _ (Fin.append a x)) (basis _ (Fin.append b y)) =
      if a = b then run ops (basis q x) (basis q y) else 0 := by
  rw [prefixWord,← swap_basis x a,← swap_basis y b,
    OwfCommit.V19CHVStartupRoutingWires.run_rename_entry,V19CHVStartupWirePadding.run_pad_entry]
  simp only [(basis r).injective.eq_iff]

private theorem call_entry (M : Machine) (n : ℕ) (query : Message) (chrono : Bits (bankWidth M n))
    (a : Bits (width M n)) :
    run (call M n) (basis _ a) (basis _ (initial M n query chrono)) =
      if a = staged M n query chrono (M.run n query) then 1 else 0 := by
  obtain ⟨bank,bits,rfl⟩ := split_bits a
  have next := V19ReversibleTransducer.runMachine_entry M n (M.fuel n)
    (V19InputSizedController.queryPrefix M n query) (List.length_take_le _ _)
    (resultCode (capacity M n) none) bits
  rw [V19InputSizedController.run_prefix M n query] at next
  simp only [resultCode_timeout,Bool.false_xor] at next
  change run (prefixWord _ (V19InputSizedController.word M n)) (basis _ (Fin.append bank bits))
      (basis _ (Fin.append chrono (registers M.program (M.fuel n) (M.fuel n)
        (V19InputSizedController.queryPrefix M n query) (resultCode (capacity M n) none)))) = _
  rw [prefix_entry,V19InputSizedController.word,resultCode_timeout,next,staged]
  simp only [append_eq]
  by_cases same : bank = chrono <;> simp [same]

private theorem follows_column {q : ℕ} (program : Word q) (A : Operator (2^q))
    (x y : Bits q) (row : Fin (2^q))
    (cols : ∀ b, run program (basis q b) (basis q x) = if b = y then 1 else 0) :
    (A * run program) row (basis q x) = A row (basis q y) := by
  rw [Matrix.mul_apply,← (basis q).sum_comp,Finset.sum_eq_single y]
  · rw [cols y,ite_eq_left rfl,mul_one]
  · intro a _ h
    rw [cols a,ite_eq_right h,mul_zero]
  · simp

/-- Run the actual bounded gate-table evaluator at its original clock.
The leading result bank is in chronological presence/data order and
the entire original evaluator register returns to its initial state. -/
theorem entry (M : Machine) (n : ℕ) (query : Message) (chrono : Bits (bankWidth M n))
    (a : Bits (width M n)) :
    run (word M n) (basis _ a) (basis _ (initial M n query chrono)) =
      if a = initial M n query (output M n query chrono) then 1 else 0 := by
  let r := M.run n query
  have fits : (V19GateResultStream.emitted r).length ≤ capacity M n := by
    cases h : M.run n query with
    | none => simp [r,h,V19GateResultStream.emitted]
    | some out =>
      have size := (M.run_bounds h).1.trans (M.run_bounds h).2
      simpa only [r,h,V19GateResultStream.emitted,Option.map_some,Option.getD_some] using
        ((show out.output.length ≤ M.fuel n from size).trans (Nat.le_add_right _ (M.fuel n)))
  have copied (i : Bits (width M n)) :
      run (V19GateResultStream.word (capacity M n) (layout M n)) (basis _ i)
          (basis _ (staged M n query chrono r)) =
        if i = staged M n query (output M n query chrono) r then 1 else 0 := by
    rw [V19GateResultStream.word_entry (capacity M n) (layout M n) r fits i _
      (result_loaded M n query chrono r),staged_copy]
  have gram : (run (call M n))ᴴ * run (call M n) = 1 :=
    Unitary.coe_star_mul_self (V19MeasuredGateError.wordUnitary (call M n))
  rw [word_eq,run_append,run_append,run_backward,← Matrix.mul_assoc,
    follows_column (call M n) _ _ _ _ (call_entry M n query chrono),
    follows_column (V19GateResultStream.word (capacity M n) (layout M n)) (run (call M n))ᴴ _ _ _ copied,
    ← follows_column (call M n) (run (call M n))ᴴ _ _ _ (call_entry M n query (output M n query chrono)),gram]
  simp [Matrix.one_apply,(basis (width M n)).injective.eq_iff]

theorem entry_blank (M : Machine) (n : ℕ) (query : Message) (a : Bits (width M n)) :
    run (word M n) (basis _ a) (basis _ (initial M n query (fun _ => false))) =
      if a = initial M n query (V19GateResultStream.forwardCode (capacity M n) (M.run n query)) then 1 else 0 := by
  simpa only [output_blank] using entry M n query (fun _ => false) a

end
end OwfCommit.V19GateResultStreamController
