import OwfCommit.Recording.SourceCircuit.Family
import OwfCommit.Machines.WordAlgorithms.Mul

/-! Bound all second-row script sizes by a computable polynomial
depending on the row length, copy number and unary input length. -/
namespace OwfCommit.SourceCircuit
open SenderMachine (Program width memory)
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmMul (times power)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program)

def boundBase (n i B : ℕ) := 3 * (n+i+B+32)+1

theorem has_limit :
    ∃ m l : ℕ, ∀ (q : Case I f H) (B : ℕ),
      (WordAlgorithmTrace.record q.1.t).length + q.1.c.length ≤ B →
      cost hf C W H q ≤ m * (boundBase q.1.n q.1.i.val B)^l := by
  obtain ⟨m,l,h⟩ := cost_poly hf C W H
  refine ⟨m,l,fun q B eq => (h q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  have a := TerminalTableInput.length q.1.n q.1.i.val [] [] [] q.1.t q.1.c q.1.sign
  unfold scale bytes boundBase
  simp only [List.length_nil] at a
  omega

def limit (n i B : ℕ) :=
  (has_limit hf C W H).choose *
    (boundBase n i B)^(has_limit hf C W H).choose_spec.choose

theorem within (q : Case I f H) (B : ℕ)
    (eq : (WordAlgorithmTrace.record q.1.t).length + q.1.c.length ≤ B) :
    cost hf C W H q ≤ limit hf C W H q.1.n q.1.i.val B :=
  (has_limit hf C W H).choose_spec.choose_spec q B eq

theorem limit_code {X : Type} {r n i B : X → ℕ} {u : X → Word}
    (input : Fits r u) (N : Computes r u (digits n)) (J : Computes r u (digits i))
    (L : Computes r u (digits B)) :
    Computes r u (digits fun x => limit hf C W H (n x) (i x) (B x)) :=
  times input (number input _) (power input
    (plus input (times input (number input 3) (plus input
      (plus input (plus input N J) L) (number input 32))) (number input 1)) _)

end
end OwfCommit.SourceCircuit
