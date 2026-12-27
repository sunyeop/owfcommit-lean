import OwfCommit.Recording.TrialWires.Valid
import OwfCommit.Arguments.Implementation.Pad

/-! Insert fresh persistent wires between an adaptive sender and every
measured environment. Transport the supplied blank embedding as well,
so the evaluation identity holds for every plan. -/
namespace OwfCommit.MeasuredProgramExtend

open ClassicalInteraction Matrix MeasuredProgramPlan FiniteGateSet
open SharedOpening (Word)
open ArgumentImplementationPad (position matrix)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open CoherentSimulationPad (zeros port slice)
open TrialWireValid (start)
open RoundSchedulePlan (pad)
open OpeningNativeControl (encoding)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry OwfCommit.NativeResponseSectors.insert_mul_outside
  from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.OpeningCommonLayoutPadding.castWord from OwfCommit.Opening.OpeningCommonLayoutPadding

variable {p m : ℕ} {α : Type}

section Word

variable (n : ℕ) (W : Word (2^p) (2^p))

def packed (i : Fin (2^(p+n))) : Fin (2^(p+n) * 2^W.env) :=
  let x := (pairBasis p n).symm i
  let v := finProdFinEquiv.symm (W.blank x.1)
  finProdFinEquiv (pairBasis p n (v.1,x.2),v.2)

theorem packed_pair (i : Fin (2^p)) (u : Fin (2^n)) :
    packed n W (pairBasis p n (i,u)) =
      finProdFinEquiv (pairBasis p n ((finProdFinEquiv.symm (W.blank i)).1,u),
        (finProdFinEquiv.symm (W.blank i)).2) := by
  simp only [packed, Equiv.symm_apply_apply]

theorem packed_injective : Function.Injective (packed n W) := by
  intro x y
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis p n).surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := (pairBasis p n).surjective y
  rw [packed_pair, packed_pair]
  intro h
  have e := finProdFinEquiv.injective h
  have f := (pairBasis p n).injective (congrArg Prod.fst e)
  have first := congrArg Prod.fst f
  have last := congrArg Prod.snd f
  have second := congrArg Prod.snd e
  have same : finProdFinEquiv.symm (W.blank i) = finProdFinEquiv.symm (W.blank j) :=
    Prod.ext first second
  have ij := W.blank.injective (finProdFinEquiv.symm.injective same)
  have uv : u = v := last
  rw [ij,uv]

def word : Word (2^(p+n)) (2^(p+n)) :=
  { ArgumentImplementationPad.widen W n with blank := ⟨packed n W, packed_injective n W⟩ }

theorem blank (h : ∀ i, W.blank i = finProdFinEquiv (i,0)) (i : Fin (2^(p+n))) :
    (word n W).blank i = finProdFinEquiv (i,0) := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis p n).surjective i
  change packed n W _ = _
  rw [packed_pair, h, Equiv.symm_apply_apply]
  rfl

theorem length : (word n W).gates.length = W.gates.length := by
  have same {d e : ℕ} (h : d=e) (l : List (SimulatorCost.Step gates d)) :
      (OwfCommit.OpeningCommonLayoutPadding.castWord h l).length = l.length := by
    subst e
    rfl
  change (ArgumentImplementationPad.widen W n).gates.length = _
  simp only [ArgumentImplementationPad.widen, same, ArgumentImplementationPad.block,
    CHVStartupRoutingWires.routeWord, CHVStartupRoutingWires.renameWord,
    CHVStartupWirePadding.padWord, List.length_map, ArgumentImplementationPad.original]

theorem columns (a b : Fin (2^p)) (u v : Fin (2^n)) (s : Fin (2^W.env)) :
    (word n W).columns (finProdFinEquiv (pairBasis p n (a,u),s)) (pairBasis p n (b,v)) =
      if u = v then W.columns (finProdFinEquiv (a,s)) b else 0 := by
  change (SimulatorCost.run (word n W).gates * ProverResponseLaw.insert (word n W).blank) _ _ =
    if u = v then (SimulatorCost.run W.gates * ProverResponseLaw.insert W.blank) _ _ else 0
  rw [OwfCommit.NativeResponseSectors.multiply_insert, OwfCommit.NativeResponseSectors.multiply_insert]
  change SimulatorCost.run (ArgumentImplementationPad.widen W n).gates _ (packed n W _) = _
  rw [packed_pair]
  obtain ⟨⟨c,t⟩,h⟩ := finProdFinEquiv.surjective (W.blank b)
  rw [← h, Equiv.symm_apply_apply]
  exact ArgumentImplementationPad.entry W n a c u v s t

theorem intertwines (s : Fin (2^W.env)) :
    slice (word n W) s * matrix p n = matrix p n * slice W s := by
  ext i b : 1
  obtain ⟨⟨a,u⟩,rfl⟩ := (pairBasis p n).surjective i
  rw [matrix,OwfCommit.NativeResponseSectors.multiply_insert,slice,ArgumentImplementationPad.slice (word n W)]
  change (word n W).columns (finProdFinEquiv (pairBasis p n (a,u),s)) (pairBasis p n (b,0)) = _
  rw [columns n W]
  by_cases h : u = 0
  · subst u
    rw [ite_eq_left rfl]
    exact ((OwfCommit.NativeResponseSectors.insert_mul_entry
      (slice W s) (position p n) a b).trans (ArgumentImplementationPad.slice W s a b)).symm
  · rw [ite_eq_right h]
    symm
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨j,e⟩
    exact h (congrArg Prod.snd ((pairBasis p n).injective e.symm))

theorem compressed (s : Fin (2^W.env)) (A : Operator (2^(p+n))) :
    ((slice (word n W) s)ᴴ * A * slice (word n W) s).submatrix (position p n) (position p n) =
      (slice W s)ᴴ * A.submatrix (position p n) (position p n) * slice W s := by
  rw [TrialWirePlan.restrict, TrialWirePlan.restrict (position p n) A]
  calc
    _ = (slice (word n W) s * matrix p n)ᴴ * A * (slice (word n W) s * matrix p n) := by
      simp only [matrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [intertwines]; simp only [matrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Word

variable (n : ℕ) (P : Plan α (2^p) m)

def add : Plan α (2^(p+n)) m where
  word h := (P.word h).map (word n)
  output := P.output

theorem add_bounded {t : ℕ} (ok : Bounded P t) : Bounded (add n P) t := by
  intro h hlen V hv
  change (P.word h).map (word n) = some V at hv
  obtain ⟨W,hW,rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨b,s,g⟩ := ok h hlen W hW
  exact ⟨blank n W b,s,(length n W).trans_le g⟩

private theorem sub_sum {ι : Type} [Fintype ι] (A : ι → Operator (2^(p+n))) :
    (∑ i, A i).submatrix (position p n) (position p n) =
      ∑ i, (A i).submatrix (position p n) (position p n) := by
  ext a b : 1
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

theorem eval_add (t : ℕ) (h : List (Bits m)) (A : α → Operator (2^(p+n))) :
    (eval (add n P) t h A).submatrix (position p n) (position p n) =
      eval P t h (fun x => (A x).submatrix (position p n) (position p n)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    have eq : (add n P).word h = (P.word h).map (word n) := rfl
    rw [eval, eval, eq]
    cases P.word h with
    | none => exact ih _
    | some W =>
      simp only [Option.map_some, sub_sum, compressed, ih]
      rfl

variable (j k : ℕ)

def extend (j k : ℕ) (P : Plan α (2^p) m) : Plan α (2^(p+j+2+(k+2))) m :=
  add (k+2) (add 2 (add j P))

@[simp] theorem output (j k : ℕ) (P : Plan α (2^p) m) :
    (extend j k P).output = P.output := rfl

theorem bounded (j k : ℕ) (P : Plan α (2^p) m) {t : ℕ} (h : Bounded P t) :
    Bounded (extend j k P) t :=
  add_bounded _ _ (add_bounded _ _ (add_bounded _ _ h))

theorem port_zero (p n : ℕ) (i : Fin (2^p)) :
    port (p := p) rfl (zeros n) i = position p n i := by
  simp [port, position, CoherentSimulationPad.zero]

theorem flag_zero (p : ℕ) (i : Fin (2^p)) :
    encoding false i = position p 2 i := by
  rw [← port_zero, CoherentSimulationPad.port_basis]
  apply congrArg (basis (p+2))
  funext x
  refine Fin.addCases (fun j => ?_) (fun j => ?_) x
  · rw [Fin.append_left]
    exact OpeningNativeControl.bits_data _ _ _
  · rw [Fin.append_right]
    simp [OpeningNativeControl.bits,zeros]

theorem start_map (p j k : ℕ) :
    start (p := p) rfl j k =
      ((position p j).trans (position (p+j) 2)).trans (position (p+j+2) (k+2)) := by
  ext i : 1
  change port (p := p+j+2) rfl (zeros (k+2))
    (encoding false (port (p := p) rfl (zeros j) i)) = _
  rw [port_zero, flag_zero, port_zero]
  rfl

@[simp] theorem start_zero (p j k : ℕ) : start (p := p) rfl j k 0 = 0 := by
  rw [start_map]
  change pairBasis (p+j+2) (k+2) (pairBasis (p+j) 2 (pairBasis p j (0,0),0),0) = 0
  rw [CoherentSimulationPad.add_zero, CoherentSimulationPad.add_zero, CoherentSimulationPad.add_zero]

theorem eval_extend (j k : ℕ) (P : Plan α (2^p) m) (t : ℕ)
    (A : α → Operator (2^(p+j+2+(k+2)))) :
    (eval (extend j k P) t [] A).submatrix (start (p := p) rfl j k) (start (p := p) rfl j k) =
      eval P t [] (fun x => (A x).submatrix (start (p := p) rfl j k) (start (p := p) rfl j k)) := by
  rw [start_map]
  change (((eval (add (k+2) (add 2 (add j P))) t [] A).submatrix
    (position (p+j+2) (k+2)) (position (p+j+2) (k+2))).submatrix
    (position (p+j) 2) (position (p+j) 2)).submatrix (position p j) (position p j) = _
  rw [eval_add,eval_add,eval_add]
  rfl

end
end OwfCommit.MeasuredProgramExtend
