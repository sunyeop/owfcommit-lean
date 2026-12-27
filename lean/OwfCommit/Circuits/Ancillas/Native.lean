import OwfCommit.Circuits.Ancillas.NativeMatrix
import OwfCommit.Circuits.Interactions.ContinuationTerminal

/-!
# Simulating a finite verifier call with temporary qubits

The block parser determines the gates, their order and their addresses.
Regrouping register dimensions preserves each selected input column and
measured work outcome. A failed load gives an empty program with an abort
report.
-/
namespace OwfCommit.FreshAncilla.Simple

open Matrix ClassicalInteraction
open CircuitContinuation (Report Equivalent follow idle idle_follow disabled)
open CircuitModel (Port Interface physical machine)
open FiniteGateSet (basis)
open SharedOpening (Word decodeReport)
open SharedOpeningProgram (Hardware)
open GateStreamPaddingOpening (Loaded load adaptive_eq)
open VerifierInputWalk (Steps)
open GateStream (Block)
open SimulatorCost (Step)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 2700

open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.CHVStartupRouting.pair_index from OwfCommit.Extraction.CHV.StartupRouting
open private OwfCommit.SharedOpeningProgram.fromBlock from OwfCommit.Model.SharedOpeningProgram

variable {q r : ℕ} (A : Simple q)

theorem run_stopped (q : ℕ) : Equivalent (stopped q).run (idle (2^q)) := by
  intro r K _ ρ
  have unit : extendReference (2^q) r (1 : Operator (2^q)) = 1 := Matrix.one_kronecker_one
  rw [idle_follow,follow_run]
  simp only [branch,stopped_column,unit,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  change (∑ _ : Fin 1, K none ρ) = _
  rw [Fintype.sum_unique]


def rawWord : Word (2^q) (2^q) :=
  ⟨A.work,⟨fun i => finProdFinEquiv (i,0),
    fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
    (Nat.pow_add 2 q A.work) ▸ A.gates⟩

theorem raw_kraus (u : Fin (2^A.work)) :
    MeasuredGateError.kraus (2^q) (2^A.work) (physical A.rawWord).columns u =
      A.column u := by
  have changeWidth {x y : ℕ} (e : x = y) (l : List (Step FiniteGateSet.gates x)) (i j : Fin y) :
      SimulatorCost.run (e ▸ l : List (Step FiniteGateSet.gates y)) i j =
        SimulatorCost.run l (Fin.cast e.symm i) (Fin.cast e.symm j) := by
    subst y
    rfl
  ext i j : 1
  rw [MeasuredGateError.kraus,OwfCommit.InstrumentDilation.discard_slice]
  change (SimulatorCost.run A.rawWord.gates * ProverResponseLaw.insert A.rawWord.blank)
    (finProdFinEquiv (i,u)) j = _
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change SimulatorCost.run ((Nat.pow_add 2 q A.work) ▸ A.gates :
      List (Step FiniteGateSet.gates (2^q * 2^A.work))) (finProdFinEquiv (i,u)) (finProdFinEquiv (j,0)) = _
  rw [changeWidth,← OwfCommit.CHVStartupRouting.pair_index,
    ← OwfCommit.CHVStartupRouting.pair_index]
  rfl

theorem raw_branch (label : Fin (2^A.work) → Report) (u : Fin (2^A.work))
    (ρ : JointOperator (2^q) r) :
    ((physical A.rawWord).measure label).instrument.branch u ρ =
      A.run.instrument.branch (A.outcome u) ρ := by
  rw [Port.measured_branch,branch]
  change extendReference _ _ (MeasuredGateError.kraus (2^q) (2^A.work)
    (physical A.rawWord).columns u) * ρ *
    (extendReference _ _ (MeasuredGateError.kraus (2^q) (2^A.work)
      (physical A.rawWord).columns u))ᴴ = _
  rw [raw_kraus]

theorem run_raw (label : Fin (2^A.work) → Report)
    (agree : ∀ u, label u = decodeReport (A.answer ((basis A.work).symm u))) :
    Equivalent A.run ((physical A.rawWord).measure label) := by
  intro r K _ ρ
  rw [follow_run,follow]
  apply Finset.sum_congr rfl
  intro u _
  change _ = K (label u) (((physical A.rawWord).measure label).instrument.branch u ρ)
  rw [raw_branch,agree]

private theorem convert {x y z : ℕ} (e : x = y) (f : 2^y = z) (g : 2^x = z) (l : Steps x) :
    (f ▸ (e ▸ l : Steps y) : List (Step FiniteGateSet.gates z)) = (g ▸ l : List (Step FiniteGateSet.gates z)) := by
  subst y
  rfl

theorem fromBlock_word (q : ℕ) (B : Block) (wide : q ≤ B.qubits) (read : Message → Message) :
    (fromBlock q B wide read).rawWord = OwfCommit.SharedOpeningProgram.fromBlock q B wide := by
  let e := B.qubits-q
  have size : 2^B.qubits = 2^q * 2^e := by rw [← pow_add,Nat.add_sub_of_le wide]
  let wrap (l : List (Step FiniteGateSet.gates (2^q*2^e))) : Word (2^q) (2^q) :=
    ⟨e,⟨fun i => finProdFinEquiv (i,0),
      fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,l⟩
  exact congrArg wrap (convert (Nat.add_sub_of_le wide).symm (Nat.pow_add 2 q e) size B.forward)

theorem loaded_word (L : Loaded (2^q)) (read : Message → Message) :
    L.word = (fromBlock q L.block (fit L) read).rawWord := by
  rw [fromBlock_word]
  have resize (p : ℕ) (hp : p = q) (dim : 2^p = 2^q) (wide : p ≤ L.block.qubits) :
      (dim ▸ OwfCommit.SharedOpeningProgram.fromBlock p L.block wide : Word (2^q) (2^q)) =
        OwfCommit.SharedOpeningProgram.fromBlock q L.block (fit L) := by
    subst p
    rfl
  exact resize _ (Nat.clog_pow _ _ Nat.one_lt_two) L.dim L.fit

/--
The extracted adaptive call agrees with the finite verifier on every
request, including rejected inputs. The observer reads precisely the
measured suffix.
-/
theorem run_snapshot (M : Hardware) (n q : ℕ) (z : Message) :
    Equivalent (snapshot M n q z).run ((machine M).act n (2^q) z) := by
  unfold snapshot
  cases h : load M n (2^q) z with
  | none =>
    refine Equivalent.trans (run_stopped q) (disabled (machine M) n (2^q) z ?_)
    simp only [machine,adaptive_eq,h,Option.map_none]
  | some L =>
    let R := fun u => (machine M).read n (z ++ u)
    let B := fromBlock q L.block (fit L) R
    have good : (machine M).load n (2^q) z = some (physical B.rawWord) := by
      simp only [machine,adaptive_eq,h,Option.map_some,loaded_word L R]
      rfl
    rw [Interface.act,Interface.select,good]
    change Equivalent B.run ((physical B.rawWord).measure
      (fun u => decodeReport ((machine M).read n (z ++ List.ofFn ((basis B.work).symm u)))))
    apply run_raw
    intro u
    rfl

end
end OwfCommit.FreshAncilla.Simple
