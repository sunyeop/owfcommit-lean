import OwfCommit.Arguments.Initialization.Word
import OwfCommit.Arguments.Initialization.Loop

/-! A whole receiver tape is read from a single fresh Hadamard block.
The equalities hold for every incoming density matrix. -/
namespace OwfCommit.ProverInitializationCoins

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open SharedOpening (Word)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open VerifierInputWalk (Steps)
open ProverInstruments (State Action)
open MeasuredGateError (kraus)
open ArgumentImplementationBlock (word)
open ArgumentImplementationPad (slice)
open ProverInitializationScript (Script probe History)
open PreKeyInstrument (measured)
open CoherentSimulationPad (zeros unzero)
open ProverResponseLaw (insert)
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
noncomputable section

open InstrumentComposition (sample)
open SourceInstrument (measured_sample)
open ProverInitializationWord (position position_bits position_zero columns position_eq gate_count)
open SimulatorCoinsInit (init start_eq length_le)
open private OwfCommit.InstrumentComposition.amplitude from OwfCommit.Quantum.InstrumentComposition

variable (p k e : ℕ)

def coin := word p e (init (p+e) p [] e)

theorem length : (coin p e).gates.length ≤ e := by
  rw [coin,gate_count]
  exact length_le.trans (by simp)

theorem amplitude (i : Fin (2^e)) :
    kraus (2^p) (2^e) (coin p e).columns i = invSqrtTwo^e • (1 : Operator (2^p)) := by
  let f := fun x : Bits e => position p (basis e x)
  have eq := start_eq (b := p) (header := []) (position p (e := e) 0) f
    (fun j => List.ofFn ((basis _).symm j)) []
    (fun j => List.length_ofFn)
    (by intro j; simp only [position_zero,List.length_nil,Nat.zero_add,List.append_nil])
    (by intro x j; simp only [f,position_bits,Equiv.symm_apply_apply,List.append_nil])
  ext a b : 1
  unfold coin
  rw [columns,eq,Matrix.sum_apply,Finset.sum_eq_single_of_mem ((basis e).symm i) (Finset.mem_univ _)]
  · simp only [f,Matrix.smul_apply,ProverResponseLaw.insert,position_eq,Equiv.apply_symm_apply,and_true,Matrix.one_apply]
  · intro x _ ne
    have neq : i ≠ basis e x := fun eq => ne ((basis e).eq_symm_apply.mpr eq.symm)
    simp [f,Matrix.smul_apply,ProverResponseLaw.insert,position_eq,neq]

private theorem mass (i : Fin (2^e)) :
    OwfCommit.InstrumentComposition.amplitude ((PMF.uniformOfFintype (Fin (2^e))) i).toReal =
      invSqrtTwo^e := by
  have sq : Real.sqrt ((2:ℝ)^e) = Real.sqrt 2 ^ e := by
    clear i
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  simp [OwfCommit.InstrumentComposition.amplitude,invSqrtTwo,PMF.uniformOfFintype_apply,Real.sqrt_inv,sq]

theorem sampled : probe (coin p e) = sample (PMF.uniformOfFintype (Fin (2^e))) (2^p) := by
  have eq : (fun i : Fin (2^e) => fun _ : Fin 1 => kraus (2^p) (2^e) (coin p e).columns i) =
      (fun i : Fin (2^e) => fun _ : Fin 1 => OwfCommit.InstrumentComposition.amplitude
        ((PMF.uniformOfFintype (Fin (2^e))) i).toReal • (1 : Operator (2^p))) := by
    funext i _
    rw [amplitude,mass]
  dsimp only [probe,Word.record,MeasuredGateError.action,sample]
  congr 1

def fair : Script (2^p) k (Bits e) := Script.call k (coin p e) (basis e).symm

theorem valid (le : e ≤ k) : (fair p k e).Valid :=
  Script.valid_call _ _ (fun _ => rfl) le ((length p e).trans le)

theorem run (le : e ≤ k) (ρ : State (2^p)) :
    (fair p k e).run 1 ρ = (PMF.uniformOfFintype (Bits e)).map (·,ρ) := by
  rw [fair,Script.call_run _ _ le,sampled,measured_sample,
    ← PermutationDecoder.map_uniform (basis e).symm,PMF.map_comp,PMF.map_comp]
  rfl

def single : Bits 1 ≃ Bool where
  toFun b := b 0
  invFun b := fun _ => b
  left_inv b := funext fun i => congrArg b (Subsingleton.elim 0 i)
  right_inv _ := rfl

def bit : Script (2^p) k Bool := (fair p k 1).map single

theorem bit_run (le : 1 ≤ k) (ρ : State (2^p)) :
    (bit p k).run 1 ρ = (PMF.uniformOfFintype Bool).map (·,ρ) := by
  rw [bit,Script.map_run,run _ _ _ le,← PermutationDecoder.map_uniform single,PMF.map_comp,PMF.map_comp]
  rfl

end
end OwfCommit.ProverInitializationCoins
