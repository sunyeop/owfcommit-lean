import OwfCommit.Circuits.RowSynthesis.Pulse
import OwfCommit.Circuits.RowOperators.Basic
import OwfCommit.Circuits.Wiring.Basic

/-! A fixed addressed row word can be used at any of the three
logical row fields. The wires outside its port remain coherent. -/
namespace OwfCommit.RowSynthesisScatter

open Matrix SimulatorCost VerifierInputWalk FiniteGateSet
open RowSynthesisPulse RowSynthesisPorts CircuitWiring
open RowSynthesisWalsh (ket)
open HeavyParentInstrument
open RowOperatorSpec (Setup frame port port_apply)
open CHVFullSpaceNode (layout gate)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

section
variable {A : Type} [Fintype A] {p q : ℕ}

omit [Fintype A] in
theorem entry (E : A → Bits p) (u : Steps p) (z : Bits p) (a : A) :
    (run u * place E) (basis p z) a = run u (basis p z) (basis p (E a)) := by
  simp [Matrix.mul_apply,place,ket,mul_ite]

theorem scatter (f : Fin p ↪ Fin q) (e : A → Bits p) (E : A → Bits q)
    {M : Matrix A A ℂ} {u : Steps p} (h : Moves u (place e) (place e) M)
    (inside : ∀ a, E a ∘ f = e a)
    (outside : ∀ a b i, i ∉ Set.range f → E a i = E b i) :
    Moves (rename f u) (place E) (place E) M := by
  unfold Moves at *
  ext j a : 1
  obtain ⟨z,rfl⟩ := (basis q).surjective j
  rw [entry,run_rename,inside]
  by_cases same : ∀ i, i ∉ Set.range f → z i = E a i
  · rw [ite_eq_left same,← entry e u _ a,h,Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    have eq : z ∘ f = e b ↔ z = E b := by
      rw [← inside]
      constructor
      · intro s
        funext i
        by_cases hit : i ∈ Set.range f
        · obtain ⟨k,rfl⟩ := hit
          exact congrFun s k
        · exact (same i hit).trans (outside a b i hit)
      · rintro rfl
        rfl
    simp [place,ket,eq]
  · rw [ite_eq_right same,Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have ne : z ≠ E b := fun s => same (fun i hi => by rw [s]; exact outside b a i hi)
    simp [place,ket,ne]

end

variable {w d p k q : ℕ} {Q : Type}
    {P : Bits w → Program (Option (Bool × Q)) d} (S : Setup P p k)
local notation "D" => CHVFullSpaceNode.dim P

def source (h : Bits w) (i : Fin D) : Bits (p+k+w+2) :=
  Fin.append (frame S.dim ((layout P).symm i).1 (S.code ((layout P).symm i).2) h)
    (fun _ : Fin 2 => false)

theorem row (h : Bits w) :
    Moves (RowOperator.word S) (place (source S h)) (place (source S h)) (gate P h) := by
  have e : place (source S h) = insert (port S h) := by
    ext i j : 1
    simp only [place,ket,ProverResponseLaw.insert,port_apply,source]
    rfl
  rw [e]
  exact RowOperator.action S h

theorem moved (h : Bits w) (f : Fin (p+k+w+2) ↪ Fin q) (E : Fin D → Bits q)
    (inside : ∀ i, E i ∘ f = source S h i)
    (outside : ∀ a b i, i ∉ Set.range f → E a i = E b i) :
    Moves (rename f (RowOperator.word S)) (place E) (place E) (gate P h) :=
  scatter f _ _ (row S h) inside outside

end
end OwfCommit.RowSynthesisScatter
