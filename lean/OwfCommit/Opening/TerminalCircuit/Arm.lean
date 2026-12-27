import OwfCommit.Opening.TerminalCircuit.View
import OwfCommit.Arguments.Initialization.Word

/-! A single terminal arm on the private p-bit input. The response is
generated coherently. Only the designated computed marker is retained as
a separate label through the second stage. -/
namespace OwfCommit.TerminalCircuitArm

open ClassicalInteraction Matrix ProverResponseLaw SimulatorCost FiniteGateSet
open TerminalCircuitView (View)
open CHVBranchTransport (embed)
open VerifierInputWalk (Steps)
open ArgumentImplementationPad (position matrix)
open EdgeDephasing (selectionProjector)
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

abbrev Coord (q : ℕ) := Fin (2^q)
def desc {q : ℕ} (i : Coord q) := List.ofFn ((basis q).symm i)

theorem desc_inj {q : ℕ} : Function.Injective (desc (q := q)) :=
  fun _ _ e => (basis q).symm.injective (List.ofFn_injective e)

@[simp] theorem desc_length {q : ℕ} (i : Coord q) : (desc i).length = q := List.length_ofFn

theorem desc_position {p : ℕ} (k : ℕ) (i : Coord p) :
    desc (position p k i) = desc i ++ List.replicate k false :=
  ProverInitializationWord.position_zero p k i

theorem empty (q : ℕ) : matrix q 0 = 1 := by
  have id (i : Coord q) : position q 0 i = i := desc_inj (by rw [desc_position]; simp)
  ext i j : 1
  simp only [matrix,ProverResponseLaw.insert,id,Matrix.one_apply]

structure Arm (p : ℕ) where
  q : ℕ
  spare : ℕ
  flags : ℕ
  input : Coord p ↪ Coord q
  blank : ∀ i, desc (input i) = desc i ++ List.replicate (q-p) false
  full : Steps q
  mark : Coord q → Bits flags
  turn : Steps (q+spare)
  read : Steps (q+spare)
  label : Coord (q+spare) → Message
  accept : Bits flags → Coord (q+spare) → Bool

namespace Arm

variable {p : ℕ} (a : Arm p)

def view (y : Bits a.flags) : View (2^(a.q+a.spare)) :=
  ⟨run a.read,a.label,a.accept y⟩

def raw : Matrix (Coord a.q) (Coord p) ℂ := run a.full * insert a.input

def columns (y : Bits a.flags) : Matrix (Coord (a.q+a.spare)) (Coord p) ℂ :=
  run a.turn * (matrix a.q a.spare * (selectionProjector (fun i => decide (a.mark i = y)) * a.raw))

def score (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool) (σ : Operator (2^p)) : ℝ :=
  ∑ y : Bits a.flags, (a.view y).score P n t b (embed (a.columns y) σ)

theorem scale (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool) (r : ℝ) (σ : Operator (2^p)) :
    a.score P n t b (r • σ) = r * a.score P n t b σ := by
  rw [score,score,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [embed,Matrix.mul_smul,Matrix.smul_mul]
  exact TerminalCircuitBlocks.Probe.scale _ _ _ _

end Arm

def flag (v : ℕ) : Bool × Bits v ≃ Bits (v+1) where
  toFun x := Fin.cons x.1 x.2
  invFun y := ⟨y 0,Fin.tail y⟩
  left_inv := by rintro ⟨b,y⟩; simp
  right_inv := Fin.cons_self_tail

section Mark

variable {p q r v : ℕ}
  (input : Coord p ↪ Coord q)
  (blank : ∀ i, desc (input i) = desc i ++ List.replicate (q-p) false)
  (full : Steps q) (ok : Coord q → Bool) (tag : Coord q → Bits v)
  (turn read : Steps (q+r)) (label : Coord (q+r) → Message)
  (allow : Bits v → Prop) [DecidablePred allow] (accept : Coord (q+r) → Bool)

def marked : Arm p where
  q := q
  spare := r
  flags := v+1
  input := input
  blank := blank
  full := full
  mark i := flag v (ok i,tag i)
  turn := turn
  read := read
  label := label
  accept y i := let x := (flag v).symm y
    x.1 && decide (allow x.2) && accept i

def branch (y : Bits v) :=
  run turn * (matrix q r * (selectionProjector (fun i => ok i && decide (tag i = y)) *
    (run full * insert input)))

local notation "test" => marked input blank full ok tag turn read label allow accept

theorem marked_columns (y : Bits v) :
    (test).columns (flag v (true,y)) = branch input full ok tag turn y := by
  have eq : (fun i => decide ((test).mark i = flag v (true,y))) =
      (fun i => ok i && decide (tag i = y)) := by
    funext i
    simp [marked,(flag v).injective.eq_iff]
  rw [Arm.columns,eq]
  rfl

theorem marked_score (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool) (σ : Operator (2^p)) :
    (test).score P n t b σ =
      ∑ y ∈ Finset.univ.filter allow,
        (View.mk (run read) label accept).score P n t b (embed (branch input full ok tag turn y) σ) := by
  have off (y : Bits v) (i : Coord (q+r)) :
      ((test).view (flag v (false,y))).accept i = false := by
    simp only [Arm.view,marked,Equiv.symm_apply_apply,Bool.false_and]
  let action := fun y : Bits (v+1) => ((test).view y).score P n t b (embed ((test).columns y) σ)
  have no (y : Bits v) : action (flag v (false,y)) = 0 :=
    View.none _ (off y) _ _ _ _ _
  change (∑ y : Bits (v+1), action y) = _
  rw [← (flag v).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [no,Finset.sum_const_zero,add_zero]
  unfold action
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases yes : allow y
  · have e : (test).view (flag v (true,y)) = View.mk (run read) label accept := by
      simp [Arm.view,marked,yes]
    rw [ite_eq_left yes,e,marked_columns]
  · rw [ite_eq_right yes]
    apply View.none
    intro i
    simp [Arm.view,marked,yes]

end Mark
end
end OwfCommit.TerminalCircuitArm
