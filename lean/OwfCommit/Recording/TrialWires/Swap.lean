import OwfCommit.Recording.TrialWires.Unitary
import OwfCommit.Circuits.AdaptiveControl.AdaptiveControlledWord

/-! Conjugating a workspace flag exchange by the physical word gives
the canonical swap on every column of the encoded logical register. -/
namespace OwfCommit.TrialWireSwap
open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningNativeControl (encoding enableWire)
open OpeningControlledGate (Word)
open ProverResponseLaw (insert)
open TrialWireUnitary (diff swap start)
open InstrumentDilation (workspace blank embed)
open scoped Classical

open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {d q : ℕ}

abbrev side (q : ℕ) (b : Bool) := insert (encoding (q := q) b)

def rail (e : Fin d ↪ Fin (2^q)) (b : Bool) := insert (e.trans (encoding b))
def delta (e : Fin d ↪ Fin (2^q)) := rail e false - rail e true

theorem rail_eq (e : Fin d ↪ Fin (2^q)) (b : Bool) : rail e b = side q b * insert e :=
  (OwfCommit.NPLocalResponse.insert_comp ..).symm

theorem selector (u : Fin (2^q)) (b : Bool) :
    (basis (q+2)).symm (encoding b u) (enableWire q) = b := by
  obtain ⟨x,rfl⟩ := (basis q).surjective u
  simp

theorem side_inj {i j : Fin (2^q)} {a b : Bool} :
    encoding a i = encoding b j ↔ a = b ∧ i = j := by
  constructor
  · intro h
    have same := congrArg (fun k => (basis (q+2)).symm k (enableWire q)) h
    simp only [selector] at same
    subst b
    exact ⟨rfl,(encoding a).injective h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def Tests (e : Fin d ↪ Fin (2^q)) (T : Word (q+2)) : Prop :=
  ∀ (x : Fin (2^q)) (b : Bool) (i : Fin (2^(q+2))),
    run T i (encoding b x) = if i = encoding (if x ∈ Set.range e then !b else b) x then 1 else 0

private theorem at_rail (e : Fin d ↪ Fin (2^q)) (b : Bool) (j : Fin d) (i : Fin (2^(q+2))) :
    ((1 - delta e * (delta e)ᴴ : Operator (2^(q+2))) * rail e b) i j =
      rail e (!b) i j := by
  have ortho (a c : Bool) : (rail e a)ᴴ * rail e c =
      if a = c then (1 : Operator d) else 0 := by
    by_cases h : a = c
    · subst c
      rw [ite_eq_left rfl]
      exact OwfCommit.ProverResponseLaw.insert_isometry _
    rw [ite_eq_right h]
    ext x y : 1
    have hc : c ≠ a := Ne.symm h
    simp [rail,Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,side_inj,hc]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,delta,
    Matrix.conjTranspose_sub,Matrix.sub_mul _ _ (rail e b),ortho,ortho]
  cases b <;> simp

theorem toggle (e : Fin d ↪ Fin (2^q)) (T : Word (q+2)) (test : Tests e T) (b : Bool) :
    run T * side q b = (1 - delta e * (delta e)ᴴ) * side q b := by
  ext i x : 1
  rw [side,OwfCommit.NativeResponseSectors.multiply_insert,
    OwfCommit.NativeResponseSectors.multiply_insert,test]
  by_cases h : x ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [ite_eq_left (Set.mem_range_self j)]
    have hh := at_rail e b j i
    rw [rail, OwfCommit.NativeResponseSectors.multiply_insert] at hh
    exact hh.symm
  · rw [ite_eq_right h]
    have col (a : Bool) (j : Fin d) : rail e a (encoding b x) j = 0 := by
      have hx : x ≠ e j := fun k => h ⟨j,k.symm⟩
      simp [rail,ProverResponseLaw.insert,side_inj,hx]
    simp only [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      delta, col, sub_zero, star_zero, mul_zero, Finset.sum_const_zero]

variable {X : Type} [Fintype X] (J : Instrument X d)
    (e : Fin d ↪ Fin (2^q)) (s : Fin (d*workspace J) ↪ Fin (2^(q+2)))
    (W : Word q)

/-- Record amplitudes on the live rail, with the idle rail reserved for
the initialized register. The word has no prescribed off-input action. -/
structure Columns : Prop where
  init : ∀ i, s (finProdFinEquiv (i,blank J)) = encoding false (e i)
  observed : insert s * embed J = side q true * (run W * insert e)
  clean : ∀ j, ∃ b x, s j = encoding b x

def controlled (W : Word q) := OpeningNativeControl.word W

def conjugate (W : Word q) (T : Word (q+2)) : Word (q+2) :=
  backward (controlled W) ++ T ++ controlled W

theorem shift (cols : Columns J e s W) :
    run (controlled W) * delta e = insert s * diff J := by
  have low : insert s * start J = rail e false := by
    ext i j : 1
    simp [Matrix.mul_apply,start,InstrumentDilation.zeroEmbedding,mul_ite,rail,ProverResponseLaw.insert,cols.init]
  rw [delta,rail_eq,rail_eq,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    controlled,side,side,OpeningNativeControl.initialized,OpeningNativeControl.initialized,
    diff,Matrix.mul_sub,low,cols.observed,rail_eq]
  simp [side,Matrix.mul_assoc]

private theorem adjoint_side (b : Bool) :
    (run (controlled W))ᴴ * side q b = side q b * (if b then (run W)ᴴ else 1) := by
  have h : (run (controlled W))ᴴ * run (controlled W) = 1 := by
    simpa only [run_backward,Matrix.conjTranspose_conjTranspose]
      using run_unitary (backward (controlled W))
  rw [← Matrix.one_mul (side q b * _), ← h, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc,controlled,side,OpeningNativeControl.initialized,Matrix.mul_assoc]
  cases b <;> simp [run_unitary]

theorem realize (cols : Columns J e s W) (T : Word (q+2)) (test : Tests e T) :
    run (conjugate W T) * insert s = insert s * swap J := by
  let M := 1 - insert s * diff J * (insert s * diff J)ᴴ
  have same : run (conjugate W T) * insert s = M * insert s := by
    have onside (b : Bool) : run (conjugate W T) * side q b = M * side q b := by
      have mul : run (controlled W) * (1 - delta e * (delta e)ᴴ) * (run (controlled W))ᴴ = M := by
        dsimp only [M]
        rw [← shift J e s W cols,Matrix.conjTranspose_mul,Matrix.mul_sub,Matrix.mul_one,
          Matrix.sub_mul,run_unitary]
        simp only [Matrix.mul_assoc]
      rw [← mul,conjugate,run_append,run_append,run_backward]
      simp only [Matrix.mul_assoc,adjoint_side]
      rw [← Matrix.mul_assoc (run T),toggle e T test]
      simp only [Matrix.mul_assoc]
    ext i j : 1
    obtain ⟨b,x,hx⟩ := cols.clean j
    rw [OwfCommit.NativeResponseSectors.multiply_insert,
      OwfCommit.NativeResponseSectors.multiply_insert,hx]
    have he := congrArg (fun m => m i x) (onside b)
    simpa only [side,OwfCommit.NativeResponseSectors.multiply_insert] using he
  rw [same]
  dsimp only [M,swap]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.conjTranspose_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_assoc (insert s * diff J) _ (insert s),
    Matrix.mul_assoc (diff J)ᴴ, OwfCommit.ProverResponseLaw.insert_isometry,
    Matrix.mul_one,Matrix.mul_assoc]

theorem reverse (cols : Columns J e s W) (T : Word (q+2)) (test : Tests e T) :
    run (backward (conjugate W T)) * insert s = insert s * (swap J)ᴴ := by
  have h : (run (conjugate W T))ᴴ * run (conjugate W T) = 1 := by
    simpa only [run_backward, Matrix.conjTranspose_conjTranspose]
      using run_unitary (backward (conjugate W T))
  rw [TrialWireUnitary.adjoint, run_backward]
  have eq := congrArg (fun m => (run (conjugate W T))ᴴ * m) (realize J e s W cols T test)
  simp only [← Matrix.mul_assoc,h,Matrix.one_mul] at eq
  conv_rhs => rw [eq,Matrix.mul_assoc _ (swap J) (swap J),TrialWireUnitary.square,Matrix.mul_one]

theorem length (W : Word q) (T : Word (q+2)) :
    (conjugate W T).length ≤ 128 * W.length + T.length := by
  have h := OpeningNativeControl.word_length W
  simp only [conjugate,controlled,backward,List.length_append,List.length_map,List.length_reverse]
  omega

end
end OwfCommit.TrialWireSwap
