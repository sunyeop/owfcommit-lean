import OwfCommit.Binding.FiniteFlagPhase
import OwfCommit.Circuits.Gates.GateStream
import OwfCommit.Circuits.Realization.MeasuredGateError
import OwfCommit.Binding.ResponseReflection

/-! A predicate on addressed basis bits can select a coherent exchange
without using a primitive basis permutation or a fresh unitary completion. -/
namespace OwfCommit.OpeningNativeExchange

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open FiniteFlagPhase SZKPhaseToggle

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.SZKPhaseReflection.not_all_aux from OwfCommit.Simulation.Implementation.PhaseReflection
open private OwfCommit.GateStream.validate_word_raw from OwfCommit.Circuits.Gates.GateStream

def selected {q : ℕ} (controls : List (Fin q)) (pattern x : Bits q) : Bool :=
  controls.all fun i => x i == pattern i

def move {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target : Fin q) (x : Bits q) : Bits q :=
  Function.update x target (xor (x target) (selected controls pattern x))

private def negated {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) : List (Fin q) :=
  controls.filter fun i => !pattern i

private def toggles {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) : List (Toggle (Fin q)) :=
  let negative := (negated controls pattern).map xToggle
  negative ++ borrowed controls target spare distinct ++ negative

private theorem toggles_correct {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) (x : Bits q) :
    execute (toggles controls pattern target spare distinct) x = move controls pattern target x := by
  let negative := negated controls pattern
  let F := execute (negative.map xToggle)
  have nodup : controls.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).2
  have flips (y : Bits q) (k : Fin q) : F y k = if k ∈ negative then !y k else y k :=
    OwfCommit.SZKPhaseReflection.not_all_aux xToggle
      (fun _ _ => by simp [xToggle,Toggle.apply,update]) negative (nodup.filter _) y k
  have untouched : target ∉ negative := fun h => (List.nodup_cons.mp distinct).1
    (List.mem_cons_of_mem _ (List.mem_filter.mp h).1)
  have test : controls.all (F x) = selected controls pattern x := by
    apply Bool.eq_iff_iff.mpr
    simp only [selected,List.all_eq_true]
    refine forall_congr' fun i => ?_
    refine forall_congr' fun hi => ?_
    rw [flips]
    simp only [negative,negated,List.mem_filter,hi,true_and]
    cases pattern i <;> cases x i <;> decide
  simp only [toggles,execute_append,borrowed_correct]
  change F (update controls target (F x)) = move controls pattern target x
  funext i
  by_cases same : i = target
  · subst i
    rw [flips,ite_eq_right untouched,update_at,test,flips,ite_eq_right untouched]
    rw [move,Function.update_self]
  · rw [flips,update_other _ _ _ same,flips]
    rw [move,Function.update_of_ne same]
    by_cases chosen : i ∈ negative <;> simp [chosen]

/-- Flip the target only on the nominated control pattern. The spare can
carry arbitrary quantum data and is restored. -/
def word {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) : WireWord q :=
  reversibleWord (toggles controls pattern target spare distinct)

def raw {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) : List RawStep :=
  reversibleRaw (toggles controls pattern target spare distinct)

@[simp] theorem decode_raw {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) :
    (raw controls pattern target spare distinct).mapM (decodeStep q) = some (word controls pattern target spare distinct) :=
  decode_reversibleRaw _

theorem word_length {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) :
    (word controls pattern target spare distinct).length ≤ 2*controls.length+(controls.length+1)^3 := by
  have flips : (negated controls pattern).length ≤ controls.length := List.length_filter_le ..
  have middle := borrowed_length_le controls target spare distinct
  simp only [word,reversibleWord_length,toggles,List.length_append,List.length_map]
  omega

/-- Emit the conjugation in execution order, reversing the input list and
toggling each instruction's adjoint bit before the exchange. -/
def reflection {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) (call : WireWord q) : WireWord q :=
  (call.reverse.map fun g => (g.1,!g.2)) ++ word controls pattern target spare distinct ++ call

def reflectionRaw {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) (call : WireWord q) : List RawStep :=
  (reflection controls pattern target spare distinct call).map GateStream.rawStep

@[simp] theorem decode_reflectionRaw {q : ℕ} (controls : List (Fin q)) (pattern : Bits q)
    (target spare : Fin q) (distinct : (target::spare::controls).Nodup) (call : WireWord q) :
    (reflectionRaw controls pattern target spare distinct call).mapM (decodeStep q) =
      some (reflection controls pattern target spare distinct call) :=
  OwfCommit.GateStream.validate_word_raw _

noncomputable section
open scoped Classical

open private OwfCommit.FiniteFlagPhase.execPerm_apply from OwfCommit.Binding.FiniteFlagPhase

theorem entry {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
    (distinct : (target::spare::controls).Nodup) (a b : Bits q) :
    run (word controls pattern target spare distinct) (basis q a) (basis q b) =
      if a = move controls pattern target b then 1 else 0 := by
  rw [word,reversibleWord_exact]
  simp [SZKPhaseColumns.column,Equiv.permCongr_apply,
    OwfCommit.FiniteFlagPhase.execPerm_apply,toggles_correct]

private theorem move_fixed {q : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target : Fin q)
    (b : Bits q) (no : selected controls pattern b ≠ true) : move controls pattern target b = b := by
  have h : selected controls pattern b = false := Bool.eq_false_iff.mpr no
  simp [move,h,Function.update_eq_self]

/-- The input and blank injections are paired by the physical toggle and
their ranges cover the selected sector. -/
structure Layout {q d : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target : Fin q) where
  input : Fin d ↪ Fin (2^q)
  blank : Fin d ↪ Fin (2^q)
  apart : ∀ i j, input i ≠ blank j
  send : ∀ i, basis q (move controls pattern target ((basis q).symm (input i))) = blank i
  receive : ∀ i, basis q (move controls pattern target ((basis q).symm (blank i))) = input i
  cover : ∀ j, selected controls pattern ((basis q).symm j) = true → j ∈ Set.range input ∨ j ∈ Set.range blank

open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_gram
  from OwfCommit.Extraction.NativeResponseSectors

variable {q d : ℕ} (controls : List (Fin q)) (pattern : Bits q) (target spare : Fin q)
  (distinct : (target::spare::controls).Nodup) (L : Layout (d := d) controls pattern target)

local notation "J" => ProverResponseLaw.insert L.input
local notation "B" => ProverResponseLaw.insert L.blank
local notation "X" => word controls pattern target spare distinct

/-- The physical exchange is the response reflection between the two basis
injections. The equality includes every spectator column. -/
theorem exchange_exact : run X = ResponseReflection.matrix J B := by
  have apart := ResponseReflection.disjoint _ _ L.apart
  have col (i j : Fin (2^q)) : run X i j =
      if i = basis q (move controls pattern target ((basis q).symm j)) then 1 else 0 := by
    obtain ⟨a,rfl⟩ := (basis q).surjective i
    obtain ⟨b,rfl⟩ := (basis q).surjective j
    simpa using entry controls pattern target spare distinct a b
  ext i j : 1
  by_cases source : j ∈ Set.range L.input
  · obtain ⟨j,rfl⟩ := source
    have h := congrArg (fun M => M i j) <|
      ResponseReflection.initialized J B (OwfCommit.NativeResponseSectors.insert_gram _) apart
    change (ResponseReflection.matrix J B * J) i j = B i j at h
    rw [OwfCommit.NativeResponseSectors.multiply_insert] at h
    rw [h,col,L.send,ProverResponseLaw.insert]
  by_cases destination : j ∈ Set.range L.blank
  · obtain ⟨j,rfl⟩ := destination
    have h := congrArg (fun M => M i j) <|
      ResponseReflection.undo J B (OwfCommit.NativeResponseSectors.insert_gram _) apart
    change (ResponseReflection.matrix J B * B) i j = J i j at h
    rw [OwfCommit.NativeResponseSectors.multiply_insert] at h
    rw [h,col,L.receive,ProverResponseLaw.insert]
  have no : selected controls pattern ((basis q).symm j) ≠ true :=
    fun m => (L.cover j m).elim source destination
  have zero : ((J-B) * (J-B)ᴴ) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have left : j ≠ L.input k := fun e => source ⟨k,e.symm⟩
    have right : j ≠ L.blank k := fun e => destination ⟨k,e.symm⟩
    simp [Matrix.conjTranspose_apply,Matrix.sub_apply,ProverResponseLaw.insert,left,right]
  rw [col,move_fixed _ _ _ _ no,Equiv.apply_symm_apply,ResponseReflection.matrix,Matrix.sub_apply,zero,sub_zero]
  rw [Matrix.one_apply]

theorem reflection_length (call : WireWord q) :
    (reflection controls pattern target spare distinct call).length ≤
      2*call.length+2*controls.length+(controls.length+1)^3 := by
  have bound := word_length controls pattern target spare distinct
  simp only [reflection,List.length_append,List.length_map,List.length_reverse]
  omega

/-- The exact conjugated reflection is a word in the original alphabet. -/
theorem reflection_exact (call : WireWord q) :
    run (reflection controls pattern target spare distinct call) =
      ResponseReflection.matrix (run call * J) (run call * B) := by
  have eq := ResponseReflection.transport J B (MeasuredGateError.wordUnitary call)
  change ResponseReflection.matrix (run call * J) (run call * B) =
    run call * ResponseReflection.matrix J B * (run call)ᴴ at eq
  change run (backward call ++ X ++ call) = _
  rw [eq,← exchange_exact controls pattern target spare distinct L]
  simp [run_append,run_backward,Matrix.mul_assoc]

end
end OwfCommit.OpeningNativeExchange
