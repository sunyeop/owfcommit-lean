import V19StringModel

/-! Final operations of the sequential string experiment. The measured
marker contains joint validity and the preceding bit values only. -/
namespace OwfCommit.V19String

open V19LastProofArm (Arm Coord marked)
open V19StringOpening (verify)
open SimulatorCost (run)
open V19LastProofView (View)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ) (x : Row)

def outputs (z : Coord (A.width n)) (i : Fin (m n)) :=
  A.opening n x.1 x.2 z i

def valid (z : Coord (A.width n)) : Bool :=
  verify P n (fun i => slot P n i.val x.1)
    (fun i => (outputs A n x z i).1) (fun i => (outputs A n x z i).2)

def earlier (i : Fin (m n)) (z : Coord (A.width n)) (j : Fin i.val) :=
  (outputs A n x z ⟨j.val,j.isLt.trans i.isLt⟩).1

def label (i : Fin (m n)) (z : Coord (A.width n)) :=
  (outputs A n x z i).1 :: (outputs A n x z i).2

def arm (i : Fin (m n)) : Arm (A.width n) :=
  marked (r := 0) (Function.Embedding.refl _) (by simp)
    (A.prepare n x.1 x.2) (valid P A n x) (earlier A n x i)
    [] (A.read n x.1 x.2) (label A n x i) (fun _ => True) (A.accept n x.1 x.2)

def view (i : Fin (m n)) : View (2^A.width n) :=
  ⟨run (A.read n x.1 x.2), label A n x i, A.accept n x.1 x.2⟩

end
end OwfCommit.V19String
