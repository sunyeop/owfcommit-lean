import OwfCommit.Circuits.GateLists.LabelClean

/-!
# Exact accepted branches with a written label

The challenger uses its protocol predicate on the public transcript,
the first physical bit, and the decoded witness. After either type
of challenge the inverse circuit restores all label and work wires.
We compare each accepted branch separately, including an arbitrary
reference. The challenger predicate itself is a parameter here.
-/
namespace OwfCommit.CircuitLabel

open Matrix
open FrontierCircuit (Device operator)
open ProverResponseLaw (insert)
open RewindCircuit (extend extend_mul)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option maxRecDepth 2400

/-- `none` keeps both bit sectors coherent. Each `some` is a single
accepted branch of the instrument that measures the bit alone. -/
def accepts (P : BitProtocol) (n : ℕ) (t : Transcript) (o : Option Bool)
    (b : Bool) (w : Message) : Bool :=
  P.verify n t b w && (match o with | none => true | some v => b == v)

def projection {d : ℕ} (P : BitProtocol) (n : ℕ) (t : Transcript)
    (bit : Fin d → Bool) (witness : Fin d → Message) (o : Option Bool) : Operator d :=
  Matrix.diagonal fun i => if accepts P n t o (bit i) (witness i) then 1 else 0

def branches {d : ℕ} (K : Option Bool → Operator d) (measure : Bool) (ρ : Operator d) :
    Operator d :=
  if measure then
    K (some true) * ρ * (K (some true))ᴴ + K (some false) * ρ * (K (some false))ᴴ
  else K none * ρ * (K none)ᴴ

theorem projected_entry {d : ℕ} (P : BitProtocol) (n : ℕ) (t : Transcript)
    (b : Fin d → Bool) (w : Fin d → Message) (m : Bool) (ρ : Operator d) (i j : Fin d) :
    branches (projection P n t b w) m ρ i j =
      if P.verify n t (b i) (w i) && P.verify n t (b j) (w j) && (!m || (b i == b j))
      then ρ i j else 0 := by
  have adj (o : Option Bool) :
      (projection P n t b w o)ᴴ = projection P n t b w o := by
    ext x y : 1
    by_cases same : x = y
    · subst y
      simp [projection,Matrix.conjTranspose_apply]
    · simp [projection,Matrix.conjTranspose_apply,same,Ne.symm same]
  cases m <;> simp only [branches,adj,Bool.false_eq_true,ite_false,
    ite_true,Matrix.add_apply]
  all_goals simp only [projection,Matrix.mul_diagonal,Matrix.diagonal_mul,accepts]
  all_goals
    by_cases hi : P.verify n t (b i) (w i) = true <;>
      by_cases hj : P.verify n t (b j) (w j) = true <;> simp [hi,hj]
  all_goals
    by_cases bi : b i = true <;> by_cases bj : b j = true <;> simp [bi,bj]

namespace Implementation

variable {A : Device} (L : Implementation A) (n : ℕ) (t : Transcript) (c : Message)
  (p : ℕ) (P : BitProtocol)

def original (A : Device) (n : ℕ) (t : Transcript) (c : Message) (p : ℕ) (P : BitProtocol) :
    Option Bool → Operator (2^p) :=
  projection P n t (fun i => (A.denote.label n t c i.val).1)
    (fun i => (A.denote.label n t c i.val).2)

def physical (n : ℕ) (t : Transcript) (p : ℕ) (P : BitProtocol) :
    Option Bool → Operator (2^L.size n p) :=
  projection P n t (L.bit n p) (L.witness n p)

theorem project_written (o : Option Bool) :
    L.physical n t p P o * insert (L.written n t c p) =
    insert (L.written n t c p) * original A n t c p P o := by
  ext j i : 1
  rw [physical,original,projection,projection,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases same : j = L.written n t c p i
  · subst j
    rw [L.bit_at,L.witness_at]
    simp [ProverResponseLaw.insert]
  · simp [ProverResponseLaw.insert,same]

/-- The physical operator first writes the label, then applies the
challenger's projector to the written label, then erases the label. -/
def branch (n : ℕ) (t : Transcript) (p : ℕ) (P : BitProtocol) (o : Option Bool) :
    Operator (2^L.size n p) :=
  operator (L.reverse n p) * L.physical n t p P o * operator (L.forward n p)

theorem branch_clean (o : Option Bool) :
    L.branch n t p P o * insert (L.clean n t c p) =
    insert (L.clean n t c p) * original A n t c p P o := by
  rw [branch,Matrix.mul_assoc,L.compute,Matrix.mul_assoc,L.project_written,
    ← Matrix.mul_assoc,L.erase]

/-- This is an equality of subnormalized output operators for each
outcome. In particular the inverse still works after projection. -/
theorem branch_joint (o : Option Bool) (r : ℕ) (ρ : Operator (2^p*r)) :
    let K := extend r (L.branch n t p P o)
    let E := extend r (insert (L.clean n t c p))
    let J := extend r (original A n t c p P o)
    K * (E * ρ * Eᴴ) * Kᴴ = E * (J * ρ * Jᴴ) * Eᴴ := by
  dsimp only
  have step := congrArg (extend r) (L.branch_clean n t c p P o)
  rw [extend_mul,extend_mul] at step
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,step,Matrix.mul_assoc _ _ _,
    ← Matrix.conjTranspose_mul,step,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

def result (measure : Bool) (ρ : Operator (2^p)) : Operator (2^p) :=
  let E := insert (L.clean n t c p)
  Eᴴ * branches (L.branch n t p P) measure (E * ρ * Eᴴ) * E

private theorem branch_result (o : Option Bool) (ρ : Operator (2^p)) :
    let K := L.branch n t p P o
    let E := insert (L.clean n t c p)
    let J := original A n t c p P o
    Eᴴ * (K * (E * ρ * Eᴴ) * Kᴴ) * E = J * ρ * Jᴴ := by
  dsimp only
  have compressed := congrArg (fun M => (insert (L.clean n t c p))ᴴ * M)
    (L.branch_clean n t c p P o)
  rw [← Matrix.mul_assoc _ (insert (L.clean n t c p)) _,
    (L.isometries n t c p).1,Matrix.one_mul] at compressed
  rw [← compressed,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem result_eq (measure : Bool) (ρ : Operator (2^p)) :
    L.result n t c p P measure ρ = branches (original A n t c p P) measure ρ := by
  cases measure
  · exact L.branch_result n t c p P none ρ
  · simp only [result,branches,ite_true,Matrix.mul_add,Matrix.add_mul]
    rw [L.branch_result n t c p P (some true) ρ,L.branch_result n t c p P (some false) ρ]

end Implementation
end
end OwfCommit.CircuitLabel
