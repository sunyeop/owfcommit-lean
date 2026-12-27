import OwfCommit.Circuits.Turing.MathlibTMEquivalence

/-!
# Charging a finite collection of classical machines

On every input the bound includes the input length, the number of
actual TM0 steps up to halting and the length of the answer. Each
machine is fixed before choosing a size bound or an input.
-/
namespace OwfCommit.PrintedCircuit

open UniformTuringMachine (Polynomial Runs)
open WordAlgorithmGrowth (Poly self const)
open Turing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

def Timed (t : ℕ → ℕ) (f : Message → Message) : Prop :=
  ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine (Option Bool) Λ),
    Finite Λ ∧ ∀ (u : Message) (m : ℕ), u.length ≤ m →
      ∃ z, Runs M u (f u) z ∧ u.length + z + (f u).length ≤ t m

variable {f : Message → Message} {t s : ℕ → ℕ}

theorem timed (h : Polynomial List.length id f) :
    ∃ t, Poly id t ∧ Timed t f := by
  obtain ⟨Λ,I,M,fin,c,k,H⟩ := h
  let elapsed := fun n : ℕ => c*(n+1)^k
  have b : Poly id elapsed := ⟨c,k,fun _ => le_rfl⟩
  have mono : Monotone elapsed :=
    fun _ _ le => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ le) k)
  have p := (self id).add b
  refine ⟨_,p.add p,Λ,I,M,fin,fun u m le => ⟨elapsed u.length,H u,?_⟩⟩
  have e := Nat.add_le_add le (mono le)
  exact Nat.add_le_add e ((H u).length.trans e)

theorem Timed.relax (h : Timed t f) (le : ∀ m, t m ≤ s m) : Timed s f := by
  obtain ⟨Λ,I,M,fin,run⟩ := h
  refine ⟨Λ,I,M,fin,fun u m e => ?_⟩
  obtain ⟨z,ok,b⟩ := run u m e
  exact ⟨z,ok,b.trans (le m)⟩

theorem Timed.one (h : Timed t f) (u : Message) (m : ℕ) (le : u.length ≤ m) :
    u.length + (f u).length ≤ t m := by
  obtain ⟨_,_,_,_,run⟩ := h
  obtain ⟨_,_,b⟩ := run u m le
  exact (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans b

theorem common_time (l : List (Message → Message))
    (h : ∀ f ∈ l, Polynomial List.length id f) :
    ∃ t, Poly id t ∧ ∀ f ∈ l, Timed t f := by
  induction l with
  | nil => exact ⟨_,const id 0,fun _ e => by cases e⟩
  | cons a l ih =>
    obtain ⟨t,p,v⟩ := timed (h a (by simp))
    obtain ⟨s,q,b⟩ := ih fun f e => h f (List.mem_cons_of_mem _ e)
    refine ⟨_,p.add q,fun f e => ?_⟩
    rcases List.mem_cons.mp e with rfl | e
    · exact v.relax fun _ => Nat.le_add_right _ _
    · exact (b f e).relax fun _ => Nat.le_add_left _ _

end OwfCommit.PrintedCircuit
