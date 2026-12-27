import OwfCommit.Circuits.Printing.Initialize
import OwfCommit.Circuits.Printing.Returned

/-!
# Identifying the loaded data with the enlarged simulator input

Both the statement and the initial bank label occur inside the physical
register. The comparison is made before the first simulator gate acts.
-/
namespace OwfCommit.PrintedCircuit

open ClassicalInteraction Matrix OutputChannel
open CircuitSimulatorSource (act act_mul)
open CircuitSimulatorTrace (embed pad wires)
open TranscriptBridge (attach)
open RewindCircuit (Rect)
open scoped Kronecker

open private OwfCommit.TranscriptBridge.read OwfCommit.TranscriptBridge.proj
  from OwfCommit.Transcripts.Simulation.Memory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option maxRecDepth 2800

variable {d a r : ℕ}

def adjoin (d a : ℕ) : Rect d (d*2^a) :=
  ((discard d (2^a)).kraus (0 : Fin (2^a)))ᴴ

theorem adjoin_eq (a : ℕ) (ρ : JointOperator d r) :
    act (adjoin d a) ρ = attach (0 : Fin (2^a)) ρ := by
  rw [act,adjoin,attach,OwfCommit.TranscriptBridge.proj,OwfCommit.TranscriptBridge.read]
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose]

theorem adjoin_entry (i : Fin (d*2^a)) (j : Fin d) :
    adjoin d a i j = if i = finProdFinEquiv (j,0) then 1 else 0 := by
  change star (if i = finProdFinEquiv (j,0) then (1 : ℂ) else 0) = _
  simp only [apply_ite star,star_one,star_zero]

theorem loaded (x : Message) (a : ℕ) (hd : 2^wires d = d) :
    SimulatorCost.run (header x a hd) * clean x d a =
      pad (roomDim x d a) *
        (adjoin (d * StatementRegister.width x) a * CompiledViews.embed x d) := by
  rw [load]
  ext i j : 1
  simp only [placed_entry,tag_val,Matrix.mul_apply,CompiledViews.embed_entry,adjoin_entry,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let k : Fin (roomDim x d a) :=
    finProdFinEquiv (finProdFinEquiv (j,StatementRegister.index x),0)
  change (if i.val = _ then (1 : ℂ) else 0) =
    if i = Fin.castLEEmb (Nat.le_pow_clog Nat.one_lt_two _) k then 1 else 0
  have value : j.val * 2^(2*x.length+1+a) + (StatementRegister.index x).val * 2^a = k.val := by
    change _ = 0 + 2^a * ((StatementRegister.index x).val + StatementRegister.width x * j.val)
    generalize (StatementRegister.index x).val = t
    rw [StatementRegister.width_eq_pow,pow_add 2 (2*x.length+1)]
    ring
  rw [value]
  by_cases e : i.val = k.val
  · rw [ite_eq_left e,ite_eq_left (Fin.ext e)]
  · rw [ite_eq_right e,ite_eq_right (fun eq => e (congrArg Fin.val eq))]

theorem loaded_joint (x : Message) (a : ℕ) (hd : 2^wires d = d) (ρ : JointOperator d r) :
    act (SimulatorCost.run (header x a hd)) (act (clean x d a) ρ) =
    embed (attach (0 : Fin (2^a)) (act (CompiledViews.embed x d) ρ)) := by
  rw [← act_mul,loaded,act_mul,act_mul,adjoin_eq]
  rfl

end
end OwfCommit.PrintedCircuit
