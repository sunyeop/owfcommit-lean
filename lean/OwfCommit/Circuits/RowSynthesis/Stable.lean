import OwfCommit.Circuits.RowSynthesis.Support
import OwfCommit.Circuits.RowSynthesis.Clean

/-! Preservation across complete probe banks, including all rejected
columns. The bit-transition rule suffices on each two-element slice.
No step has to use the same matrix on different slices. -/
namespace OwfCommit.RowSynthesisStable

open Matrix SimulatorCost VerifierInputWalk FiniteGateSet
open RowSynthesisPorts RowSynthesisPulse RowSynthesisClean RowSynthesisSupport
open RowSynthesisHistory
open RowSynthesisWalsh (ket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z] {p n : ℕ}
  {u : Steps p} {S : Set (Bits p)}

def stays (S : Set (Bits p)) (u : Steps p) (x : Bits p) :=
  check S * (run u * ket x) = run u * ket x

omit [Fintype A] in
theorem covered {e : A → Bits p} {f : B → Bits p} {M : Matrix B A ℂ}
    (moves : Moves u (place e) (place f) M) (a : A) (ok : ∀ b, f b ∈ S) : stays S u (e a) := by
  have h := check_columns S f ok
  have g : check S * (run u * place e) = run u * place e := by
    unfold Moves at moves
    rw [moves,← Matrix.mul_assoc,h]
  ext i _ : 1
  exact congrFun (congrFun g i) a

theorem full (h : ∀ x ∈ S, stays S u x) : Keeps S u := by
  let e := fun a : S => a.val
  have eq : Set.range e = S := by
    ext x
    exact ⟨by rintro ⟨a,rfl⟩; exact a.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
  have inj : Function.Injective e := Subtype.val_injective
  have ok : check S * (run u * place e) = run u * place e := by
    ext i a : 1
    exact congrFun (congrFun (h a.val a.property) i) ()
  rw [← eq]
  apply of_moves inj (T := (place e)ᴴ * (run u * place e))
  unfold Moves
  rw [← Matrix.mul_assoc,← check_range inj,eq,ok]

theorem chain {f : Fin n → Steps p} (h : ∀ i, Keeps S (f i)) :
    Keeps S (RowSynthesisHistory.sequence f) := by
  induction n with
  | zero => simp [RowSynthesisHistory.sequence,Keeps,run]
  | succ n ih =>
    rw [RowSynthesisHistory.sequence,List.ofFn_succ,List.flatten_cons]
    exact (h 0).append (ih (f := Fin.tail f) fun i => h i.succ)

variable [DecidableEq A] [DecidableEq Z]
    (e : Z → Bits n → A → Bits p)

def all (e : Z → Bits n → A → Bits p) (x : (A × Bits n) × Z) := e x.2 x.1.2 x.1.1

omit [Fintype Z] [DecidableEq Z] in
theorem chronological {f : Fin n → Steps p} {W : Matrix A A ℂ}
    (law : ∀ z, Tests W (fun h => place (e z h)) f) :
    Keeps (Set.range (all e)) (RowSynthesisHistory.sequence f) := by
  apply chain
  intro i
  apply full
  rintro _ ⟨⟨⟨a,h⟩,z⟩,rfl⟩
  let g := fun x : A × Bool => e z (Function.update h i x.2) x.1
  have act : Moves (f i) (place g) (place g) (RowSynthesisHadamard.query W) := law z i h
  have h0 : all e ((a,h),z) = g (a,h i) := by simp [all,g]
  rw [h0]
  exact covered act _ (fun b => ⟨((b.1,Function.update h i b.2),z),rfl⟩)

theorem stable (C : Code p n) (W : Matrix A A ℂ)
    (inj : Function.Injective (all e))
    (start : ∀ z h, ∃ M, Moves C.prepare (place (e z h)) (place (e z h)) M)
    (law : ∀ z, Tests W (fun h => place (e z h)) C.test)
    {G M : Matrix ((A × Bits n) × Z) ((A × Bits n) × Z) ℂ}
    (grid : Moves C.grid (place (all e)) (place (all e)) G)
    (phase : Moves C.phase (place (all e)) (place (all e)) M) :
    Keeps (Set.range (all e)) C.word := by
  have init : Keeps (Set.range (all e)) C.prepare := by
    apply full
    rintro _ ⟨⟨⟨a,h⟩,z⟩,rfl⟩
    obtain ⟨_,act⟩ := start z h
    exact covered act a (fun b => ⟨((b,h),z),rfl⟩)
  have forward : Keeps (Set.range (all e)) C.forward :=
    (init.append (chronological e law)).append (of_moves inj grid)
  exact (forward.append (of_moves inj phase)).append forward.reverse

end
end OwfCommit.RowSynthesisStable
