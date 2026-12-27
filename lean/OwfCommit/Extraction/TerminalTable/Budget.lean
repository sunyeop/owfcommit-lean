import OwfCommit.Extraction.SenderMemory.Script
import OwfCommit.Recording.PhaseProbes.LoadEmit

/-! The six actions share a polynomial slot width. Both possible
reflections and the complete final copy are charged to the budget. -/
namespace OwfCommit.TerminalTable
open SenderMemoryScript MeasuredProgramPlan
open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin WordAlgorithmRelease
open GateArithmeticTable (room index)
open GateStream (rawStep encodeStep)
open VerifierInputLoad (instructions cast_raw)
open WordAlgorithmSequence (serial count)
open ResponseSamplerLocal (bounded_bind)
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p v : X → ℕ} {u : X → Word}
    {S : ∀ x, Script (p x) (v x)}

theorem copy_static (input : Fits r u) (P : Computes r u (digits p)) :
    Static r u (fun x => copy (p x)) := by
  refine ⟨fun _ _ => rfl,P,?_⟩
  have C := PhaseProbeLoad.load_emit (address := fun _ i => .inr i) input P P
    (plus (room input P) (index input P) (number (room input P) 2))
  apply C.output
  intro x
  apply congrArg (serial encodeStep)
  exact (cast_raw (pow_add 2 (p x) (p x)) (ArgumentImplementationOutput.copy (p x))).symm

def charge {n : ℕ} (W : Row n) := W.env + W.gates.length

theorem charge_code {W : ∀ x, Row (p x)} (input : Fits r u) (B : Static r u W) :
    Computes r u (digits fun x => charge (W x)) := by
  apply WordAlgorithmSum.numEq (plus input B.env (count input B.commands))
  intro x
  simp only [charge,instructions,List.length_map]

theorem row_bound {n k : ℕ} {W : Row n} {α : Type} (post : Bits W.env → α)
    (base : ∀ i, W.blank i = finProdFinEquiv (i,0)) (le : charge W ≤ k) :
    Bounded (MeasuredProgramLocal.action k W post) 1 := by
  unfold charge at le
  exact MeasuredProgramLocal.bounded k W post base (by omega) (by omega)

def cost {n w : ℕ} (T : Script n w) :=
  charge T.prepare + charge T.phase + charge T.accepted + charge T.sector +
    charge (T.reflect false) + charge (T.reflect true) + charge (copy n)

theorem cost_code (input : Fits r u) (B : Built r u S) :
    Computes r u (digits fun x => cost (S x)) :=
  plus input (plus input (plus input (plus input (plus input (plus input
    (charge_code input B.prepare) (charge_code input B.phase))
    (charge_code input B.accepted)) (charge_code input B.sector))
    (charge_code input (B.reflect false))) (charge_code input (B.reflect true)))
    (charge_code input (copy_static input B.width))

theorem budget (input : Fits r u) (B : Built r u S) :
    ∃ f, Poly r f ∧ ∀ x k, f x ≤ k →
      Bounded (run (S x) k) 6 ∧
      (S x).prepare.env ≤ k ∧ (S x).phase.env ≤ k ∧
      (S x).accepted.env ≤ k ∧ (S x).sector.env ≤ k ∧
      (∀ b, ((S x).reflect b).env ≤ k) ∧ p x ≤ k := by
  refine ⟨fun x => cost (S x),size input (cost_code input B),?_⟩
  intro x k low
  change cost (S x) ≤ k at low
  unfold cost at low
  have reflect (b : Bool) : charge ((S x).reflect b) ≤ k := by cases b <;> omega
  have env {W : Row (p x)} (le : charge W ≤ k) : W.env ≤ k := (Nat.le_add_right ..).trans le
  refine ⟨?_,env (by omega),env (by omega),env (by omega),env (by omega),
    fun b => env (reflect b),env (W := copy (p x)) (by omega)⟩
  unfold run
  refine bounded_bind _ 1 _ (s := 5) (row_bound _ (B.prepare.blank x) (by omega)) ?_
  intro _
  refine bounded_bind _ 1 _ (s := 4) (row_bound _ (B.phase.blank x) (by omega)) ?_
  intro _
  refine bounded_bind _ 1 _ (s := 3) (row_bound _ (B.accepted.blank x) (by omega)) ?_
  intro a
  refine bounded_bind _ 1 _ (s := 2) (row_bound _ (B.sector.blank x) (by omega)) ?_
  intro b
  refine bounded_bind _ 1 _ (s := 1) (row_bound _ ((B.reflect b).blank x) (reflect b)) ?_
  intro _
  exact row_bound _ (fun _ => rfl) (by omega)

end
end OwfCommit.TerminalTable
