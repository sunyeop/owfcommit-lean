import OwfCommit.Arguments.Reduction.GridNPRecover
import OwfCommit.Arguments.Reduction.GridNPUniform
import OwfCommit.Arguments.Verification.NetTemplate
import OwfCommit.Arguments.Verification.NetUniform
import OwfCommit.Arguments.Verification.NetCorrect

/-! Compile the finite evolution into a uniform family of NAND circuits.
The unused initial values of non-input wires do not affect the result. -/
namespace OwfCommit.GridNP

open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmSlice
open VerifierNetwork

variable {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
  (S : System α) (e : α ≃ Fin (k+1))
  {w fuel : Message → ℕ} (hw : ∀ x, 0 < w x)

theorem realize_grid (W : Computes List.length id (digits w))
    (F : Computes List.length id (digits fuel)) :
    Nonempty (Realization (rule S) (fun x => net e x (w x) (fuel x) (hw x))) := by
  obtain ⟨T⟩ := VerifierNetwork.template (rule S)
  exact VerifierNetwork.realize T _ (VerifierNetwork.uniform T _ (uniform e hw W F))

omit [Fintype α] in
theorem from_inputs (U : Realization (rule S) (fun x => net e x (w x) (fuel x) (hw x)))
    (x : Message) (s : Sat.Assignment (U.size x)) :
    CircuitNP.accepts (U.circuit x) s =
      S.answer (evolve S (joinWords x ((List.ofFn s).take (w x))) (fuel x) 0) := by
  obtain ⟨a,h,inputs,final⟩ := U.correct x s
  have ew : (U.circuit x).width = w x := U.width x
  have le : w x ≤ U.size x := ew ▸ (U.circuit x).bound
  have len : ((List.ofFn s).take (w x)).length = w x := by
    rw [List.length_take,List.length_ofFn,min_eq_left (by omega)]
  have bits (j : ℕ) (lt : j < w x) :
      ((List.ofFn s).take (w x))[j]? = some (a j) := by
    rw [List.getElem?_take,ite_eq_left lt,List.getElem?_ofFn,dite_eq_left (by omega)]
    exact congrArg some (inputs ⟨j,by omega⟩ lt).symm
  exact final.trans (output S e h len bits)

include e hw in
/-- The circuit size and the descriptor routines depend only on the
statement, certificate width and clock. -/
theorem compile_grid (W : Computes List.length id (digits w))
    (F : Computes List.length id (digits fuel)) :
    ∃ (v : Message → ℕ) (C : ∀ x, CircuitNP.Circuit (v x)), CircuitNP.Uniform v C ∧
      (∀ x, (C x).width = w x) ∧
      (∀ x s, CircuitNP.accepts (C x) s =
        S.answer (evolve S (joinWords x ((List.ofFn s).take (w x))) (fuel x) 0)) := by
  obtain ⟨U⟩ := realize_grid S e hw W F
  exact ⟨U.size,U.circuit,U.uniform,U.width,from_inputs S e hw U⟩

end OwfCommit.GridNP
