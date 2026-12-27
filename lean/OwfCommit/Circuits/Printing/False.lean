import OwfCommit.Circuits.Printing.Outcome

/-!
# Falsity on the full physical support of the length-uniform circuit

The predicate on the right side of false_iff quantifies over all
measured suffixes, including the two auxiliary bits. The statement
reader receives only the preceding work bits and measurement history.
-/
namespace OwfCommit.PrintedCircuit.Static.Initial

open ArgumentReduction RelationExecution
open CircuitFreshSource (Source)
open FreshAncilla (suffix results address)
open CircuitDefer (record)
open FiniteGateSet (basis)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

def label (m : ℕ) (z : Fin (2^(m+2))) : Bits m :=
  fun i => (basis (m+2)).symm z (Fin.castAdd 2 i)

theorem label_record {m : ℕ} (x : Bits m) : label m (record x) = x := by
  funext i
  simp only [label,record,Equiv.symm_apply_apply,Fin.append_left]

def FalseOnly (R : Relation) (F : Family) (d w s : ℕ → ℕ)
    (out : ∀ n, Bits (w n+s n) → Message) : Prop :=
  ∀ n z, mass F (d n) (w n) (s n) n z ≠ 0 →
    ¬ HasWitness R (out n (label (w n+s n) z))

variable {B : Source} {F : Family} (h : Realizes id CircuitAdaptiveSource.request B.operations F)

theorem read (n : ℕ) (i : B.Outcome n) :
    B.out n (label _ (B.index n i)) = B.statement n i := by
  rw [Source.index,address,suffix,label_record]
  rfl

include h

theorem support (n : ℕ) (z : Fin (2^(B.work n+B.records n+2))) :
    mass F (B.data n) (B.work n) (B.records n) n z ≠ 0 ↔
      ∃ i ∈ (B.law n).support, B.index n i = z := by
  constructor
  · intro g
    have present : z ∈ Set.range (B.index n) := by
      by_contra bad
      exact g (zero h n z bad)
    obtain ⟨i,rfl⟩ := present
    rw [weight h] at g
    exact ⟨i,g,rfl⟩
  · rintro ⟨i,g,rfl⟩
    rw [weight h]
    exact g

theorem false_iff (R : Relation) :
    B.FalseOnly R ↔ FalseOnly R F B.data B.work B.records B.out := by
  constructor
  · intro f n z a
    obtain ⟨i,g,rfl⟩ := (support h n z).mp a
    rw [read]
    exact f n i g
  · intro f n i g
    rw [← read]
    exact f n (B.index n i) ((support h n _).mpr ⟨i,g,rfl⟩)

end
end OwfCommit.PrintedCircuit.Static.Initial
