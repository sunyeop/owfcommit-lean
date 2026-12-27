import OwfCommit.Arguments.Verifiers.ActiveVerifierQuantum

/-! A two-dimensional verifier copies its private basis bit into the
workspace and issues the copied bit as the graph challenge. -/
namespace OwfCommit.ActiveVerifierQuantum

open Matrix ClassicalInteraction GuessCircuitCost RewindCircuit SimulatorCost FiniteGateSet
open scoped BigOperators Classical Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def copyGate : Local 5 := .cnot 2 4 (by decide)

private abbrev copyChannel : OperationalVerifierChannel.Code where
  memory := 2
  extra := 1
  body := [stepOf copyGate]
  within := by decide
  fixedFlag := by
    intro s hs
    have eq : s = stepOf copyGate := List.mem_singleton.mp hs
    subst s
    decide

def copyPrivateBit : Code := ⟨copyChannel, fun u => decide (u.val = 3)⟩

open private OwfCommit.OperationalVerifierChannel.Code.entry from OwfCommit.Arguments.Verifiers.OperationalVerifierChannel
open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.RewindCircuit.zeroEmbedding from OwfCommit.Simulation.RewindCircuit

private theorem copy_entry (a b : Fin 2) (u : Fin 4) :
    copyChannel.channel.kraus () u a b = if a = b ∧ u.val = 2+b.val then 1 else 0 := by
  let C := copyChannel.ordinary.circuit copyChannel.ordinary_preserves
  let k (v : Fin 4) := finProdFinEquiv (b,v)
  have zero : C.zero = 0 := by decide
  change (C.finish.kraus u * C.forward) a b = _
  rw [OwfCommit.InstrumentDilation.discard_slice]
  change (C.U * C.Z) (finProdFinEquiv (a,u)) b = _
  rw [Circuit.Z,zero,Matrix.mul_apply]
  change (∑ j : Fin 8, copyChannel.ordinary.restricted (finProdFinEquiv (a,u)) j *
    OwfCommit.RewindCircuit.zeroEmbedding 2 (0 : Fin 4) j b) = _
  rw [Finset.sum_eq_single_of_mem (k 0) (Finset.mem_univ _)]
  swap
  · intro t _ ne
    simp [OwfCommit.RewindCircuit.zeroEmbedding,k,ne]
  simp only [OwfCommit.RewindCircuit.zeroEmbedding,k,ite_true,mul_one]
  change (copyChannel.program [stepOf (.x (3 : Fin 5)),stepOf copyGate]).restricted
    (finProdFinEquiv (a,u)) (finProdFinEquiv (b,(0 : Fin 4))) = _
  rw [OwfCommit.OperationalVerifierChannel.Code.entry]
  let W := copyChannel.ordinary
  let src := Fin.castLEEmb W.capacity (finProdFinEquiv (b,(0 : Fin 4)))
  let dst := Fin.castLEEmb W.capacity (finProdFinEquiv (a,u))
  let x := (basis 5).symm src
  let y := (basis 5).symm dst
  let mid := Function.update x (3 : Fin 5) (!x 3)
  change run [stepOf (.x (3 : Fin 5)),stepOf copyGate] dst src = _
  rw [show dst = basis 5 y from (Equiv.apply_symm_apply _ _).symm,
    show src = basis 5 x from (Equiv.apply_symm_apply _ _).symm]
  rw [run,run,run,Matrix.one_mul,Matrix.mul_apply,Finset.sum_eq_single_of_mem (basis 5 mid) (Finset.mem_univ _)]
  swap
  · intro j _ ne
    rw [show j = basis 5 ((basis 5).symm j) by rw [Equiv.apply_symm_apply]]
    simp only [step_forward,x_entry]
    rw [ite_eq_right, mul_zero]
    intro same
    change (basis 5).symm j = mid at same
    exact ne ((Equiv.apply_symm_apply _ _).symm.trans (congrArg (basis 5) same))
  rw [step_forward,step_forward,x_entry,ite_eq_left (show mid = _ from rfl),mul_one]
  rw [show copyGate = .cnot 2 4 (by decide) from rfl,cnot_entry]
  have eq : y = Function.update mid 4 (xor (mid 4) (mid 2)) ↔ a = b ∧ u.val = 2+b.val := by
    fin_cases a <;> fin_cases b <;> fin_cases u <;> decide
  simp only [eq]

private theorem true_kraus : copyChannel.channel.kraus () (3 : Fin 4) = Matrix.single (1 : Fin 2) 1 1 := by
  ext a b : 1
  rw [copy_entry]
  fin_cases a <;> fin_cases b <;> simp [Matrix.single]

/-- The selected challenge distinguishes the two private basis inputs. -/
theorem copyPrivateBit_true (a : Fin 2) :
    ((challenge copyPrivateBit 2).branch (some true) (Matrix.single a a 1 ⊗ₖ (1 : Operator 1))).trace =
      if a = 1 then 1 else 0 := by
  rw [challenge,dite_eq_left (show 2 = copyPrivateBit.channel.memory from rfl),classified_branch]
  change (∑ u : Fin 4, if some true = some (decide (u.val = 3)) then
    extendReference 2 1 (copyChannel.channel.kraus () u) * (Matrix.single a a 1 ⊗ₖ (1 : Operator 1)) *
      (extendReference 2 1 (copyChannel.channel.kraus () u))ᴴ else 0).trace = _
  simp only [Option.some.injEq,true_eq_decide_iff,show ∀ u : Fin 4, u.val = 3 ↔ u = 3 from fun u =>
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let K := copyChannel.channel.kraus () (3 : Fin 4)
  let D : Operator 2 := Matrix.single a a 1
  let R : Operator 1 := 1
  change (((K ⊗ₖ R) * (D ⊗ₖ R)) * (K ⊗ₖ R)ᴴ).trace = _
  have eq : K = Matrix.single (1 : Fin 2) 1 1 := true_kraus
  rw [eq,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  fin_cases a <;> simp [D,R,Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single,Fin.sum_univ_two]

end
end OwfCommit.ActiveVerifierQuantum
