import V19DirectedStatementEdgeReadout
import V19DirectedGraphEvaluatorCompiler
import V19ReversibleTransducer

/-! Compute the machine's result, use its actual result bank to update the
edge target, and undo the statement call. Only the edge target survives. -/
namespace OwfCommit.V19DirectedStatementEdge

open ArgumentReduction DirectedHamiltonian HamiltonianProtocol Matrix SimulatorCost V19FiniteGateSet
open V19UniformWordMachine V19UniformDirectedCompiler
open V19ReversibleTransducer (qubits registers)
open V19ReversibleTransducerIO (inputCode resultWidth resultCode)
open V19ReversibleTransducerLogic (Layout)
open V19CHVStartupWirePadding (padWord pairBasis)
open V19OpeningControlledGate (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

open private OwfCommit.V19ReversibleTransducerSchedule.outputWire
  OwfCommit.V19ReversibleTransducerSchedule.start_output from V19ReversibleTransducerSchedule

abbrev capacity (M : Machine) (n m : ℕ) : ℕ := m+M.fuel n
abbrev bodyWidth (M : Machine) (n m : ℕ) : ℕ := qubits M.program m (M.fuel n)
abbrev width (M : Machine) (n m : ℕ) : ℕ := bodyWidth M n m+2

private def resultWire (M : Machine) (n m : ℕ) :
    Fin (resultWidth (capacity M n m)) ↪ Fin (bodyWidth M n m) :=
  OwfCommit.V19ReversibleTransducerSchedule.outputWire (2*m)
    (V19ReversibleTransducerStep.width M.program (capacity M n m))
    (resultWidth (capacity M n m)) (M.fuel n)

private def target (q : ℕ) : Fin (q+2) := Fin.natAdd q (0 : Fin 2)
private def spare (q : ℕ) : Fin (q+2) := Fin.natAdd q (1 : Fin 2)

private theorem body_ne_rail {q : ℕ} (i : Fin q) (j : Fin 2) :
    Fin.castAdd 2 i ≠ Fin.natAdd q j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = q+j.val at h
  omega

private def queryLayout (M : Machine) (n m : ℕ) : Layout (width M n m) (resultWidth (capacity M n m)) 1 where
  input := (resultWire M n m).trans ⟨Fin.castAdd 2,fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin (width M n m) => i.val) h)⟩
  output := ⟨fun _ => target (bodyWidth M n m),fun _ _ _ => Subsingleton.elim _ _⟩
  spare := spare (bodyWidth M n m)
  input_ne_output i _ := body_ne_rail (resultWire M n m i) 0
  input_ne_spare i := body_ne_rail (resultWire M n m i) 1
  output_ne_spare := by
    intro i h
    have eq := congrArg Fin.val h
    change bodyWidth M n m+0 = bodyWidth M n m+1 at eq
    omega

private def forward (M : Machine) (n m : ℕ) : Word (width M n m) :=
  padWord 2 (V19ReversibleTransducer.compileMachine M n m)

private def query (M : Machine) (n m u v : ℕ) : Word (width M n m) :=
  V19ReversibleTransducerLogic.word (queryLayout M n m)
    (fun _ => V19DirectedStatementEdgeReadout.formula (capacity M n m) u v)

private def reverseWord {q : ℕ} (w : Word q) : Word q := w.reverse.map fun step => (step.1,!step.2)

/-- Run the fixed transducer and the edge query, and undo the transducer. -/
def word (M : Machine) (n m u v : ℕ) : Word (width M n m) :=
  forward M n m ++ query M n m u v ++ reverseWord (forward M n m)

private theorem word_eq (M : Machine) (n m u v : ℕ) :
    word M n m u v = forward M n m ++ query M n m u v ++ backward (forward M n m) := rfl

theorem word_length (M : Machine) (n m u v : ℕ) :
    let c := capacity M n m
    (word M n m u v).length ≤
      2*(V19ReversibleTransducer.compileMachine M n m).length + (2*(2*(c+1))+(2*(c+1)+1)^3)*(c+2) := by
  let c := capacity M n m
  have bound := V19ReversibleTransducerLogic.word_length (queryLayout M n m)
    (fun _ => V19DirectedStatementEdgeReadout.formula c u v) (2*(c+1))
    (fun _ t ht => V19DirectedStatementEdgeReadout.formula_arity c u v t ht)
  rw [Fintype.sum_unique] at bound
  have size := bound.trans (Nat.mul_le_mul_left _ (V19DirectedStatementEdgeReadout.formula_count c u v))
  rw [word_eq,V19ReversibleTransducerUncompute.uncompute_length,forward,V19CHVStartupWirePadding.padWord_length]
  exact Nat.add_le_add_left size _

private def packed (M : Machine) (n m : ℕ) (input : Message)
    (out : Bits (resultWidth (capacity M n m))) (rail : Bits 2) : Bits (width M n m) :=
  Fin.append (registers M.program m (M.fuel n) input out) rail

private def blankResult (M : Machine) (n m : ℕ) : Bits (resultWidth (capacity M n m)) := fun _ => false

def initial (M : Machine) (n m : ℕ) (input : Message) (rail : Bits 2) : Bits (width M n m) :=
  packed M n m input (blankResult M n m) rail

private theorem packed_basis (M : Machine) (n m : ℕ) (input : Message)
    (out : Bits (resultWidth (capacity M n m))) (rail : Bits 2) :
    basis (width M n m) (packed M n m input out rail) =
      pairBasis (bodyWidth M n m) 2 (basis _ (registers M.program m (M.fuel n) input out),basis 2 rail) := by
  rw [V19CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

private theorem output_loaded (M : Machine) (n m : ℕ) (input : Message) (rail : Bits 2)
    (out : Bits (resultWidth (capacity M n m))) :
    V19ReversibleTransducerLogic.read (queryLayout M n m) (packed M n m input out rail) = out := by
  funext i
  change Fin.append (registers M.program m (M.fuel n) input out) rail
      (Fin.castAdd 2 (resultWire M n m i)) = out i
  rw [Fin.append_left]
  exact OwfCommit.V19ReversibleTransducerSchedule.start_output (inputCode m input) out i

private theorem packed_eq {q : ℕ} {x y : Bits q} {r s : Bits 2} :
    Fin.append x r = Fin.append y s ↔ x = y ∧ r = s := by
  constructor
  · intro h
    constructor
    · funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd 2 i)
    · funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd q i)
  · rintro ⟨rfl,rfl⟩
    rfl

noncomputable section

private theorem forwarded_entry (M : Machine) (n m : ℕ) (input : Message) (bound : input.length ≤ m)
    {out : Result} (complete : M.run n input = some out) (rail : Bits 2) (a : Bits (width M n m)) :
    run (forward M n m) (basis _ a) (basis _ (initial M n m input rail)) =
      if a = packed M n m input (resultCode (capacity M n m) (some out)) rail then 1 else 0 := by
  let q := bodyWidth M n m
  let b := registers M.program m (M.fuel n) input (blankResult M n m)
  let y := resultCode (capacity M n m) (some out)
  obtain ⟨⟨i,j⟩,eq⟩ := (pairBasis q 2).surjective (basis (width M n m) a)
  obtain ⟨i,rfl⟩ := (basis q).surjective i
  obtain ⟨j,rfl⟩ := (basis 2).surjective j
  have column : a = Fin.append i j := by
    apply (basis (width M n m)).injective
    rw [← eq,V19CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [initial,packed_basis,← eq,forward,V19CHVStartupWirePadding.run_pad_entry,
    V19ReversibleTransducer.runMachine_entry M n m input bound (blankResult M n m),complete,column]
  simp only [blankResult,Bool.false_xor,packed,packed_eq,(basis 2).injective.eq_iff]
  by_cases h₁ : i = registers M.program m (M.fuel n) input y <;> by_cases h₂ : j = rail <;>
    simp [y] at h₁ ⊢ <;> simp [h₁,h₂]

def changed (rail : Bits 2) (bit : Bool) : Bits 2 :=
  Function.update rail 0 (xor (rail 0) bit)

private theorem query_result (M : Machine) (n m u v : ℕ) (input : Message)
    (out : Result) (bound : out.output.length < capacity M n m+1) (rail : Bits 2) :
    V19ReversibleTransducerLogic.apply (queryLayout M n m)
        (fun _ => V19DirectedStatementEdgeReadout.formula (capacity M n m) u v)
        (packed M n m input (resultCode (capacity M n m) (some out)) rail) =
      packed M n m input (resultCode (capacity M n m) (some out))
        (changed rail (V19DirectedGraphEvaluator.targetBit out.output u v)) := by
  let z := packed M n m input (resultCode (capacity M n m) (some out)) rail
  let F := fun _ : Fin 1 => V19DirectedStatementEdgeReadout.formula (capacity M n m) u v
  let L := queryLayout M n m
  let answer := V19DirectedGraphEvaluator.targetBit out.output u v
  have left (i : Fin (bodyWidth M n m)) :
      V19ReversibleTransducerLogic.apply L F z (Fin.castAdd 2 i) =
        packed M n m input (resultCode (capacity M n m) (some out)) (changed rail answer) (Fin.castAdd 2 i) := by
    rw [V19ReversibleTransducerLogic.apply_other L F z _ (fun _ => body_ne_rail i 0)]
    simp [z,packed]
  have right (i : Fin 2) :
      V19ReversibleTransducerLogic.apply L F z (Fin.natAdd (bodyWidth M n m) i) =
        packed M n m input (resultCode (capacity M n m) (some out)) (changed rail answer) (Fin.natAdd (bodyWidth M n m) i) := by
    fin_cases i
    · change V19ReversibleTransducerLogic.apply L F z (L.output 0) = _
      rw [V19ReversibleTransducerLogic.apply_output,show V19ReversibleTransducerLogic.read L z = _ from
        output_loaded M n m input rail (resultCode (capacity M n m) (some out)),
        V19DirectedStatementEdgeReadout.formula_eval _ _ _ _ bound]
      change xor (Fin.append _ rail (Fin.natAdd (bodyWidth M n m) 0)) _ =
        Fin.append _ (changed rail answer) (Fin.natAdd (bodyWidth M n m) 0)
      rw [Fin.append_right,Fin.append_right,changed,Function.update_self]
    · have different : ∀ i, Fin.natAdd (bodyWidth M n m) (1 : Fin 2) ≠ L.output i :=
        fun i => (L.output_ne_spare i).symm
      change V19ReversibleTransducerLogic.apply L F z (Fin.natAdd (bodyWidth M n m) 1) = _
      rw [V19ReversibleTransducerLogic.apply_other L F z _ different]
      simp [z,packed,changed]
  funext i
  exact Fin.addCases left right i

private theorem query_entry (M : Machine) (n m u v : ℕ) (input : Message)
    (out : Result) (bound : out.output.length < capacity M n m+1) (rail : Bits 2) (a : Bits (width M n m)) :
    run (query M n m u v) (basis _ a) (basis _ (packed M n m input (resultCode (capacity M n m) (some out)) rail)) =
      if a = packed M n m input (resultCode (capacity M n m) (some out))
        (changed rail (V19DirectedGraphEvaluator.targetBit out.output u v)) then 1 else 0 := by
  rw [query,V19ReversibleTransducerLogic.entry,query_result M n m u v input out bound rail]

private theorem multiply_column {q : ℕ} (w : Word q) (A : Operator (2^q))
    (x y : Bits q) (row : Fin (2^q))
    (cols : ∀ b, run w (basis q b) (basis q x) = if b = y then 1 else 0) :
    (A * run w) row (basis q x) = A row (basis q y) := by
  rw [Matrix.mul_apply,← (basis q).sum_comp,Finset.sum_eq_single y]
  · rw [cols y,ite_eq_left rfl,mul_one]
  · intro i _ h
    rw [cols i,ite_eq_right h,mul_zero]
  · simp

private theorem clean_entry {q : ℕ} (body copy : Word q) (x y x' y' : Bits q)
    (forwardX : ∀ i, run body (basis q i) (basis q x) = if i = x' then 1 else 0)
    (forwardY : ∀ i, run body (basis q i) (basis q y) = if i = y' then 1 else 0)
    (copied : ∀ i, run copy (basis q i) (basis q x') = if i = y' then 1 else 0)
    (a : Bits q) :
    run (body ++ copy ++ backward body) (basis q a) (basis q x) = if a = y then 1 else 0 := by
  have gram : (run body)ᴴ * run body = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (run_unitary body))
  rw [run_append,run_append,run_backward,← Matrix.mul_assoc,
    multiply_column body ((run body)ᴴ * run copy) x x' (basis q a) forwardX,
    multiply_column copy (run body)ᴴ x' y' (basis q a) copied,
    ← multiply_column body (run body)ᴴ y y' (basis q a) forwardY,gram]
  simp [Matrix.one_apply,(basis q).injective.eq_iff]

/-- The actual result wires feed the adjacency query. Both the result bank
and the transducer workspace return to their initialized values. The two
extra wires can begin in any basis state. -/
theorem run_entry (M : Machine) (n m u v : ℕ) (input : Message) (fits : input.length ≤ m)
    {out : Result} (complete : M.run n input = some out) (rail : Bits 2) (a : Bits (width M n m)) :
    run (word M n m u v) (basis _ a) (basis _ (initial M n m input rail)) =
      if a = initial M n m input (changed rail (V19DirectedGraphEvaluator.targetBit out.output u v)) then 1 else 0 := by
  have room : out.output.length < capacity M n m+1 := by
    have size := (M.run_bounds complete).1.trans (M.run_bounds complete).2
    unfold capacity
    omega
  exact clean_entry (forward M n m) (query M n m u v) _ _ _ _
    (fun i => forwarded_entry M n m input fits complete rail i)
    (fun i => forwarded_entry M n m input fits complete _ i)
    (fun i => query_entry M n m u v input out room rail i) a

/-- Specialize the complete word to the admissible fixed directed compiler.
The only supplied classical data are the original statement, its input-width
bound, and the public endpoints. -/
theorem statement_entry {R : Relation} (C : Compiler R) (n m : ℕ) (x : Message)
    (fits : (statementInput n x).length ≤ m) (e : Edge (C.toBinary.toReduction.target n x).vertices)
    (rail : Bits 2) (a : Bits (width C.statements (n+x.length) m)) :
    run (word C.statements (n+x.length) m e.val.1.val e.val.2.val) (basis _ a)
        (basis _ (initial C.statements (n+x.length) m (statementInput n x) rail)) =
      if a = initial C.statements (n+x.length) m (statementInput n x)
        (changed rail ((C.toBinary.toReduction.target n x).graph e)) then 1 else 0 := by
  have targetValue : V19DirectedGraphEvaluator.targetBit (C.toBinary.statement n x) e.val.1.val e.val.2.val =
      (C.toBinary.toReduction.target n x).graph e := by
    rw [← V19DirectedGraphEvaluator.answer_eq]
    exact V19DirectedGraphEvaluator.answer_target n (C.toBinary.statement n x) e
  simpa only [targetValue] using
    run_entry C.statements (n+x.length) m e.val.1.val e.val.2.val (statementInput n x) fits (statement_run C n x) rail a

end
end OwfCommit.V19DirectedStatementEdge
