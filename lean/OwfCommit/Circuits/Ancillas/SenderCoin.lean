import OwfCommit.Circuits.Ancillas.SenderZero
import OwfCommit.Circuits.Ancillas.Coin

/-!
# One temporary qubit changes the available binary tests

At retained dimension one, a Hadamard on a single fresh qubit realizes
the half-identity effect for either answer. With no work qubits, any
valid program and deterministic readout has either zero or identity
effect. The comparison fixes the retained dimension and concerns a
single binary call.
-/
namespace OwfCommit.CircuitFreshSender.Coin
open ClassicalInteraction Matrix
open CircuitDefer (Program Valid)
open FreshAncilla (bits results zeroHistory)
open FreshAncilla.Coin (toss valid coin value value_index index choices toss_slice
  old_path history)
open FiniteGateSet (basis invSqrtTwo)
open NativeSenderOpening (readEffect)
open private OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet
open private OwfCommit.FreshAncilla.Coin.sandwich from OwfCommit.Circuits.Ancillas.CoinAction
noncomputable section
set_option maxHeartbeats 590000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false

def test : Instrument Bool 1 :=
  binary (q := 0) (w := 1) toss valid (fun z => z 0)

private theorem test_kraus (b : Bool) (i : Fin coin.outcomes) :
    test.kraus b i = if value i = b then invSqrtTwo • (1 : Operator 1) else 0 := by
  have read : bits (results 1 0 i).1 (results 1 0 i).2 0 = value i :=
    Fin.append_left _ _ (0 : Fin 1)
  simp only [test,binary,toss_slice,read]

private theorem one_branch {M : Type} [AddCommMonoid M] (b : Bool)
    (F : Operator 1 → M) (zero : F 0 = 0) :
    (∑ i : Fin coin.outcomes, F (test.kraus b i)) = F (invSqrtTwo • (1 : Operator 1)) := by
  rw [← choices.sum_comp,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · change F (test.kraus b (index b)) = _
    rw [test_kraus,value_index,ite_eq_left rfl]
  · intro c _ ne
    change F (test.kraus b (index c)) = 0
    rw [test_kraus,value_index,ite_eq_right ne,zero]

theorem fair_effect (b : Bool) :
    readEffect test b = (1/2 : ℂ) • (1 : Operator 1) := by
  refine (one_branch b (fun K => Kᴴ * K) (by simp)).trans ?_
  have h : star invSqrtTwo = invSqrtTwo := by simp [invSqrtTwo]
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,h,OwfCommit.FiniteGateSet.scale_square]

theorem fair_joint (b : Bool) {r : ℕ} (ρ : JointOperator 1 r) :
    test.branch b ρ = (1/2 : ℂ) • ρ := by
  refine (one_branch b (fun K => extendReference 1 r K * ρ * (extendReference 1 r K)ᴴ)
    (by simp)).trans ?_
  have unit : extendReference 1 r 1 = 1 := Matrix.one_kronecker_one
  rw [map_smul,unit]
  exact OwfCommit.FreshAncilla.Coin.sandwich ρ

theorem old_effect {s : ℕ} (A : Program 0 s) (ok : Valid A) (t : Bits s → Bool) (b : Bool) :
    readEffect (AdaptiveSender.binary A ok t) b =
      if t (history A) = b then 1 else 0 := by
  let I := AdaptiveSender.binary A ok t
  change (∑ i : Fin (2^s), (I.kraus b i)ᴴ * I.kraus b i) = _
  rw [Finset.sum_eq_single_of_mem (basis s (history A)) (Finset.mem_univ _)]
  · simp only [I,AdaptiveSender.binary,Equiv.symm_apply_apply,old_path A ok,ite_true]
    split <;> simp
  · intro i _ ne
    simp only [I,AdaptiveSender.binary,old_path A ok,Equiv.symm_apply_eq,
      ite_eq_right ne,ite_self,Matrix.mul_zero]

theorem different {s : ℕ} (A : Program 0 s) (ok : Valid A) (t : Bits s → Bool) (b : Bool) :
    readEffect test b ≠ readEffect (AdaptiveSender.binary A ok t) b := by
  rw [fair_effect,old_effect]
  intro h
  have e := congrArg (fun M : Operator 1 => M 0 0) h
  split at e <;> norm_num at e

theorem one_work_needed (b : Bool) :
    ¬ ∃ (s : ℕ) (A : Program 0 s) (ok : Valid A) (t : Bits (0+s) → Bool),
      readEffect test b = readEffect (binary (q := 0) (w := 0) A ok t) b := by
  rintro ⟨s,A,ok,t,h⟩
  let g := fun v : Bits s => t (bits (w := 0) 0 v)
  have eq : g ∘ zeroHistory = t := by
    funext v
    exact congrArg t (FreshAncilla.bits_zeroHistory v)
  rw [← eq,zero_binary] at h
  exact different A ok g b h

end
end OwfCommit.CircuitFreshSender.Coin
