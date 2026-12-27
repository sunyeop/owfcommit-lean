import OwfCommit.Circuits.Realization.NativeGateCallLayout

/-! Run the clocked gate table, route its output to native validation,
execute the selected block, and uncompute the table and route. -/
namespace OwfCommit.NativeGateCall

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet UniformWordMachine
open ReversibleTransducer ReversibleTransducerIO
open OpeningControlledGate (Word)
open AdaptivePhysicalStream (zeros)
open CHVStartupWirePadding (padWord pairBasis)
open NativeGateCallLayout
open SharedOpeningProgram (Hardware)
open GateStreamPaddingOpening (load Loaded)

open private OwfCommit.NativeGateDispatch.onRight OwfCommit.NativeGateDispatch.onRight_column
  OwfCommit.NativeGateDispatch.prepend from OwfCommit.Circuits.Realization.NativeGateDispatch
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

local notation "onRight" => OwfCommit.NativeGateDispatch.onRight
local notation "onRight_column" => OwfCommit.NativeGateDispatch.onRight_column
local notation "prepend" => OwfCommit.NativeGateDispatch.prepend
local notation "insert_comp" => OwfCommit.NPLocalResponse.insert_comp

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private def prepare (M : Machine) (n q lower : ℕ) : Word (total M n q lower) :=
  padWord (dispatcherWidth M n q lower) (InputSizedController.word M n) ++
    GateResultStream.word (cap M n) (layout M n q lower)

noncomputable def word (M : Machine) (n q lower : ℕ) : Word (total M n q lower) :=
  prepare M n q lower ++
    onRight (controllerWidth M n) (NativeGateDispatch.word q (capacity M n) lower) ++
    backward (prepare M n q lower)

noncomputable section
open scoped Classical

/-- The query stays in its original initialized controller register and
the dispatcher's input and scratch start blank. -/
def inputBank (M : Machine) (n q lower : ℕ) (query : Message) :
    Fin (2^q) ↪ Fin (2^total M n q lower) :=
  bank M n q lower (blank M n query) []

private theorem controller (M : Machine) (n q lower : ℕ) (query : Message) :
    run (padWord (dispatcherWidth M n q lower) (InputSizedController.word M n)) *
      ProverResponseLaw.insert (inputBank M n q lower query) =
        ProverResponseLaw.insert (bank M n q lower (ready M n query) []) := by
  ext a i : 1
  obtain ⟨⟨u,v⟩,rfl⟩ := (pairBasis (controllerWidth M n) (dispatcherWidth M n q lower)).surjective a
  obtain ⟨bits,rfl⟩ := (basis (controllerWidth M n)).surjective u
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  let j := NativeGateDispatch.rawBank q (capacity M n) lower [] i
  change run (padWord _ (InputSizedController.word M n)) (pairBasis _ _ (basis _ bits,v))
    (pairBasis _ _ (basis _ (blank M n query),j)) = _
  rw [CHVStartupWirePadding.run_pad_entry]
  have runTable := ReversibleTransducer.runMachine_entry M n (M.fuel n)
    (InputSizedController.queryPrefix M n query) (List.length_take_le _ _) (zeros _) bits
  rw [InputSizedController.run_prefix] at runTable
  simp only [zeros,Bool.false_xor] at runTable
  change run (InputSizedController.word M n) (basis _ bits) (basis _ (blank M n query)) =
    (if bits = ready M n query then 1 else 0) at runTable
  rw [runTable]
  change (if v = j then if bits = ready M n query then (1 : ℂ) else 0 else 0) =
    (if pairBasis _ _ (basis _ bits,v) = pairBasis _ _ (basis _ (ready M n query),j) then 1 else 0)
  simp only [(pairBasis (controllerWidth M n) (dispatcherWidth M n q lower)).injective.eq_iff,
    Prod.mk.injEq,(basis (controllerWidth M n)).injective.eq_iff]
  by_cases a : bits = ready M n query <;> by_cases b : v = j <;> simp [a,b]

private abbrev emitted (M : Machine) (n : ℕ) (query : Message) :=
  GateResultStream.emitted (M.run n query)

private theorem prepared (M : Machine) (n q lower : ℕ) (query : Message) :
    run (prepare M n q lower) * ProverResponseLaw.insert (inputBank M n q lower query) =
      ProverResponseLaw.insert (bank M n q lower (ready M n query) (emitted M n query)) := by
  rw [prepare,run_append,Matrix.mul_assoc,controller,streams]

private theorem executes (M : Machine) (n q lower : ℕ) (query : Message) (U : Operator (2^q))
    (action : let E := ProverResponseLaw.insert (NativeGateDispatch.rawBank q (capacity M n) lower (emitted M n query))
      run (NativeGateDispatch.word q (capacity M n) lower) * E = E * U) :
    run (word M n q lower) * ProverResponseLaw.insert (inputBank M n q lower query) =
      ProverResponseLaw.insert (inputBank M n q lower query) * U := by
  let pre := prepare M n q lower
  let C := NativeGateDispatch.word q (capacity M n) lower
  let E := ProverResponseLaw.insert (inputBank M n q lower query)
  let F := ProverResponseLaw.insert (bank M n q lower (ready M n query) (emitted M n query))
  have move : run pre * E = F := prepared M n q lower query
  have acted : run (onRight (controllerWidth M n) C) * F = F * U := by
    change _ * ProverResponseLaw.insert (bank M n q lower (ready M n query) (emitted M n query)) = _
    have law := onRight_column C (ready M n query)
    rw [bank,← insert_comp,← Matrix.mul_assoc,law,Matrix.mul_assoc,action,← Matrix.mul_assoc,insert_comp]
    rfl
  have erase : run (backward pre) * F = E := by
    rw [← move,← Matrix.mul_assoc,run_backward]
    have gram : (run pre)ᴴ * run pre = 1 := Unitary.coe_star_mul_self (MeasuredGateError.wordUnitary pre)
    rw [gram,Matrix.one_mul]
  change run (pre ++ onRight (controllerWidth M n) C ++ backward pre) * E = E * U
  rw [run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,move,acted,← Matrix.mul_assoc,erase]

theorem rejected (M : Machine) (n q lower : ℕ) (query : Message)
    (no : NativeGateValidation.accepts (capacity M n) lower (emitted M n query) = false) :
    run (word M n q lower) * ProverResponseLaw.insert (inputBank M n q lower query) =
      ProverResponseLaw.insert (inputBank M n q lower query) := by
  simpa only [Matrix.mul_one] using executes M n q lower query 1 (by
    dsimp only
    rw [Matrix.mul_one]
    exact NativeGateDispatch.rejected no)

theorem accepted (M : Machine) (n lower : ℕ) (query : Message) {b : GateStream.Block}
    (ok : GateStream.decode (emitted M n query) = some b) (lo : lower ≤ b.qubits) (s : ℕ) :
    let E := ProverResponseLaw.insert (inputBank M n (b.qubits+s) lower query)
    run (word M n (b.qubits+s) lower) * E = E * run (padWord s b.forward) := by
  exact executes M n (b.qubits+s) lower query _
    (NativeGateDispatch.accepted ok ((emitted_fits M n query).trans (Nat.le_succ _)) lo s)

theorem native_rejected (H : Hardware) (n d q : ℕ) (query : Message) (bad : load H n d query = none) :
    let lower := NativeGateValidation.minimum (capacity H.gates n) d
    let E := ProverResponseLaw.insert (inputBank H.gates n q lower query)
    run (word H.gates n q lower) * E = E := by
  dsimp only
  apply rejected
  have room : (NativeGateValidation.output H n query).length ≤ capacity H.gates n :=
    (NativeGateValidation.output_fits H n query).trans (by unfold capacity cap; omega)
  change NativeGateValidation.accepts _ _ (NativeGateValidation.output H n query) = false
  rw [NativeGateValidation.native_at H n d _ query room,bad]
  rfl

theorem native_accepted (H : Hardware) (n d q : ℕ) (query : Message) (room : H.gates.fuel n ≤ q)
    {L : Loaded d} (loaded : load H n d query = some L) :
    let lower := NativeGateValidation.minimum (capacity H.gates n) d
    let E := ProverResponseLaw.insert (inputBank H.gates n q lower query)
    ∃ code : Word q,
      GateStreamPadding.interpretAt GateStream.Block.forward q (NativeGateValidation.output H n query) = some code ∧
      run (word H.gates n q lower) * E = E * run code := by
  dsimp only
  have ⟨ran,ok⟩ := GateStreamPaddingOpening.load_some H n d query loaded
  have space := (GateStreamPaddingOpening.loaded_width_le H n d query loaded).trans room
  have raw : NativeGateValidation.output H n query = L.result.output := by simp [NativeGateValidation.output,ran]
  have decoded : GateStream.decode (emitted H.gates n query) = some L.block := by
    change GateStream.decode (NativeGateValidation.output H n query) = some L.block
    rw [raw,ok]
  rw [raw,NativeGateValidation.minimum,ite_eq_left L.dim]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le space
  exact ⟨_,GateStreamPadding.interpretAt_forward_add ok s,accepted H.gates n _ query decoded L.fit s⟩

end

theorem word_length (M : Machine) (n q lower : ℕ) : (word M n q lower).length =
    2*((InputSizedController.word M n).length +
      (GateResultStream.word (cap M n) (layout M n q lower)).length) +
    (NativeGateDispatch.word q (capacity M n) lower).length := by
  have lengthRight {r : ℕ} (p : ℕ) (L : Word r) : (onRight p L).length = L.length := by
    simp [OwfCommit.NativeGateDispatch.onRight]
  simp only [word,prepare,List.length_append,backward,List.length_map,List.length_reverse,
    CHVStartupWirePadding.padWord_length,lengthRight]
  omega

end OwfCommit.NativeGateCall
