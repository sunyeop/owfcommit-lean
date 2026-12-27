import OwfCommit.Recording.EstimatorCircuit.Plan
import OwfCommit.Recording.TrialSubspace.Words
import OwfCommit.Machines.InstructionReading.Reverse
import OwfCommit.Recording.TrialSubspace.Toggle




/-! Generate the two gate schedules and the workspace eraser uniformly
from the source word and the allocated wire counts. -/
namespace OwfCommit.EstimatorCircuit
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose WordAlgorithmSub
open WordAlgorithmPredicate (natLt iteWord)
open WordAlgorithmSum (numEq)
open ResponseSamplerData (Serves Access)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (Given)
open GateArithmeticTable (room lift index)
open WordAlgorithmSequence (serial)
open VerifierInputList (Commands)
open VerifierInputWalk (Steps)
open GateStream (rawStep encodeStep)
open GuessCircuitCompile (Device Emits)
open TrialSubspace TrialSubspace.Emit
open TrialWirePlan (schedule)
open SimulatorCost (backward)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p m k w q : X → ℕ} {u : X → Word}
    {D : ∀ x, Device (2^p x)}

theorem bits_code (fit : Fits r u) (P : Computes r u (digits p)) (E : Emits r u D) :
    Computes r u (digits fun x => (D x).word.bits) := by
  apply numEq (minus fit (minus fit E.1 (number fit 2)) P)
  intro x
  simp [PhysicalWorkspace.Program.q,PhysicalWorkspace.Program.p,
    Nat.clog_pow _ _ Nat.one_lt_two]

theorem suffix_code (fit : Fits r u) (P : Computes r u (digits p))
    (M : Computes r u (digits m)) : Routed r u (fun i => suffix (p i) (m i)) :=
  plus (room fit M) (lift fit M P) (index fit M)

theorem selectors_code (ok : ∀ i, w i+4 ≤ m i) (fit : Fits r u)
    (P : Computes r u (digits p)) (W : Computes r u (digits w)) :
    Routed r u (fun i => selectors (p i) (ok i)) := by
  have N := number fit 2
  have h := room fit N
  exact plus h (lift fit N P) (plus h (lift fit N W) (index fit N))

theorem inner_code (ok : ∀ i, (D i).word.bits+4 ≤ m i) (fit : Fits r u)
    (P : Computes r u (digits p)) (M : Computes r u (digits m)) (E : Emits r u D) :
    Routed r u (fun i => innerWires (p i) (ok i) (Nat.clog_pow _ _ Nat.one_lt_two)) := by
  have h := room fit E.1
  have A := index fit E.1
  have C := number h 2
  have N := lift fit E.1 (plus fit P M)
  apply (iteWord h (natLt h A C) (plus h (minus h N C) A) (minus h A C)).output
  intro i
  simp only [innerWires,active,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,
    Fin.castLEEmb_apply, Fin.val_castLE,digits]
  split <;> rfl

theorem inv_commands {g : ∀ x, Steps (q x)} (fit : Fits r u)
    (C : Commands r u (fun x => (g x).map rawStep)) :
    Commands r u (fun x => (backward (g x)).map rawStep) := by
  apply (InstructionReaderReverse.inverse fit C).output
  intro i
  exact congrArg (serial encodeStep) (InstructionReaderReverse.inverse_map (g i)).symm

variable (ok : ∀ i, (D i).word.bits+4 ≤ m i)
    (time : ∀ i, budget (D i) (m i) ≤ k i)
    (fit : Fits r u) (P : Computes r u (digits p)) (M : Computes r u (digits m))
    (E : Emits r u D)
include fit P M E

theorem rot_commands :
    Commands r u (fun x => (rotationWord (D x) (ok x)).map rawStep) :=
  CircuitWiringCommands.commands
    (fun i => innerWires (p i) (ok i) (Nat.clog_pow _ _ Nat.one_lt_two))
    (fun i => (D i).word.forward) fit E.1 (plus fit P M) (inner_code ok fit P M E) E.2

theorem turn_commands :
    Commands r u (fun x => (turnWord (p x) (ok x)).map rawStep) :=
  CircuitWiringCommands.commands (fun i => selectors (p i) (ok i))
    (fun _ => prepare) fit (number fit 2) (plus fit P M)
    (selectors_code ok fit P (bits_code fit P E))
    (literal fit (serial encodeStep (prepare.map rawStep)))

theorem forward_serves :
    Serves r u (fun i => (schedule (rotationWord (D i) (ok i))
      (rot_len (D i) (ok i) (time i))).plan) (fun _ => 1) unitCode :=
  bare_serves (W := fun i => rotationWord (D i) (ok i)) _ (rot_commands ok fit P M E)

theorem inverse_serves :
    Serves r u (fun i => (schedule (backward (rotationWord (D i) (ok i)))
      ((back_len _).trans_le (rot_len (D i) (ok i) (time i)))).plan) (fun _ => 1) unitCode :=
  bare_serves (W := fun i => backward (rotationWord (D i) (ok i))) _
    (inv_commands fit (rot_commands ok fit P M E))

end
end OwfCommit.EstimatorCircuit




/-! A non-destructive test of the device can be generated uniformly
by concatenating two disjoint tests on the same output bit. -/
namespace OwfCommit.EstimatorCircuit
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose WordAlgorithmSub
open WordAlgorithmBit (uniformBits)
open ResponseSamplerData (Serves Access Slots)
open WordAlgorithmList (concatenate)
open WordAlgorithmSequence (serial)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open GuessCircuitCompile (Device Emits)
open TrialSubspace TrialSubspace.Emit
open TrialWireCompare (check cost)
open CoherentSimulationPad (zeros)
open FiniteFlagPhase (reversibleWord)
open TrialWireReport (short)
open private OwfCommit.TrialSubspace.Emit.report_raw from OwfCommit.Recording.TrialSubspace.Words
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p q n m k : X → ℕ} {u : X → Word}
    {D : ∀ x, Device (2^p x)}

theorem checked_commands {s : ∀ i, Fin (n i) ↪ Fin (q i)} {v : ∀ i, Bits (n i)}
    {time : ∀ i, cost (n i) ≤ k i} {space : ∀ i, 2 ≤ k i}
    (fit : Fits r u)
    (S : Serves r u (fun i => (check (s i) (v i) (time i) (space i)).plan)
      (fun _ => 1) bitCode) :
    Commands r u (fun i => (reversibleWord (TrialWireCompare.program (s i) (v i))).map
      rawStep) := by
  have h : Slots r u (fun i => ([] : List (Bits (k i)))) :=
    ⟨literal fit [],number fit 0⟩
  apply (S.command id _ (Access.same fit) h (fun _ => Nat.zero_lt_one)).output
  intro i
  exact congrArg (serial encodeStep)
    (OwfCommit.TrialSubspace.Emit.report_raw (TrialWireCompare.program (s i) (v i)))

variable (ok : ∀ i, (D i).word.bits+4 ≤ m i) (time : ∀ i, budget (D i) (m i) ≤ k i)
    (fit : Fits r u) (P : Computes r u (digits p)) (M : Computes r u (digits m))
    (K : Computes r u (digits k)) (E : Emits r u D)

include fit P M K E
theorem match_serves :
    Serves r u (fun i => (matchRun (D i) (ok i)
      (enough (D i) (time i)).2.2.2.1).plan) (fun _ => 1) bitCode := by
  have V := bits_code fit P E
  have H := plus fit P V
  have Q := plus fit P M
  have len (i) : cost 2 ≤ k i := by
    have a := (enough (D i) (time i)).2.2.2.1
    omega
  have sp (i) := (enough (D i) (time i)).2.2.2.2
  have one := check_span (s := fun i => selectors (p i) (ok i)) (v := fun _ => zeros 2)
    len sp fit Q (number fit 2) K H
    (fun i j => by simp [selectors,Nat.add_assoc]) (literal fit (List.ofFn (zeros 2)))
  have two := check_head (n := fun _ => 1) (c := fun i => casesWires (D i) (ok i))
    (w := fun _ _ => true) len sp fit Q (number fit 1) K H P
    (fun _ => rfl) (fun i j => by fin_cases j; rfl)
    (fun i => by have := ok i; omega) (literal fit (List.ofFn fun _ : Fin 2 => true))
  have C : Commands r u (fun i => (reversibleWord (matchCode (D i) (ok i))).map rawStep) := by
    simp only [matchCode, reversibleWord, List.map_append]
    exact concatenate fit (checked_commands fit one) (checked_commands fit two)
  exact report_serves (L := fun i => matchCode (D i) (ok i)) K (number fit 2)
    (fun i => short _ (sp i) ((match_cost _ _).trans (enough _ (time i)).2.2.2.1))
    C (first_decoder (n := fun _ => 1))

omit E in
theorem blank_serves :
    Serves r u (fun i => (blankRun (p := p i)
      (enough (D i) (time i)).2.1 (enough (D i) (time i)).2.2.2.2).plan)
      (fun _ => 1) bitCode := by
  apply check_span (s := fun i => suffix (p i) (m i)) (v := fun i => zeros (m i))
    (fun i => (enough (D i) (time i)).2.1) (fun i => (enough (D i) (time i)).2.2.2.2)
    fit (plus fit P M) M K P (fun _ _ => rfl)
  apply (uniformBits fit M false).output
  intro i
  apply List.ext_getElem
  · simp
  · intro j a b
    simp [zeros]

end
end OwfCommit.EstimatorCircuit
