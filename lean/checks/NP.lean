import V19Theorems
import V19RoutineProofEqual
import V19CircuitProofPacket

/-! Checks on the verification and graph reductions. No one-way function
is needed to check the witness transformation or the rejected statements. -/
namespace OwfCommit.VerifierChecks

open ArgumentReduction V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofSlice (joinBound split)
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofRelease (machine literal)
open V19CircuitProofPacket (cat)

/-- A statement is the witness followed by one true bit. This has both
yes and no instances and allows a zero-length witness. -/
def suffix : Relation := fun x w => x = w ++ [true]

theorem recognized : V19MachineNP.IsNP suffix := by
  let r := fun y : Message × Message => y.1.length + y.2.length
  have a : Fits r Prod.fst := (self r).mono fun _ => Nat.le_add_right _ _
  have b : Fits r Prod.snd := (self r).mono fun _ => Nat.le_add_left _ _
  have input := joinBound a b
  obtain ⟨X,W⟩ := split (u := Prod.fst) (v := Prod.snd) input
  have verify := V19RoutineProofEqual.words input X (cat input W (literal input [true]))
  obtain ⟨M,run⟩ := machine verify (fits_of_computes verify input)
  refine ⟨⟨1,1,M,?_,?_⟩⟩
  · intro x w h
    change x = w ++ [true] at h
    rw [h]
    simp
    omega
  · intro x w
    obtain ⟨⟨out,t⟩,exec,eq⟩ := run (x,w)
    change out = [decide (x = w ++ [true])] at eq
    subst out
    exact ⟨_,t,exec,decide_eq_true_iff⟩

theorem rejected : ¬ HasWitness suffix [] := by
  rintro ⟨w,h⟩
  simp [suffix] at h

/-- A single pair of actual machines translates the yes instance and
rejects every proposed ordering for the no instance at every length. -/
theorem test_reduction :
    ∃ D : V19UniformDirectedCompiler.Compiler suffix,
      ∀ n, DirectedHamiltonian.relation (D.toBinary.statement n [true])
        (D.toBinary.witness n [true] []) ∧
      ¬ HasWitness DirectedHamiltonian.relation (D.toBinary.statement n []) := by
  obtain ⟨D⟩ := V19NP.compiler (V19MachineNP.of_machine recognized)
  exact ⟨D,fun n => ⟨D.toBinary.preserve n _ _ rfl,
    fun g => rejected (D.toBinary.reflect n [] g)⟩⟩

example : V19NP.decode [] = [] := rfl
example : V19NP.decode [false,false,false] = [] := rfl
example : V19NP.decode [true,false,true,true,false,false] = [true,false,true] := rfl
example : V19NP.decode ((List.ofFn (V19NP.seed 6 [true,false,false])).take 5) =
    [true,false,false] := V19NP.decode_seed _ (by decide) (by decide)

def emptyCNF : V19Sat.Formula 0 0 := fun _ _ _ => false
def impossible : V19Sat.Formula 0 1 := fun _ _ _ => false

example : DirectedHamiltonian.relation (V19Sat.statement emptyCNF)
    (V19Sat.witness emptyCNF (fun _ => false)) :=
  V19Sat.preserve _ _ (fun j => Fin.elim0 j)

example : ¬ HasWitness DirectedHamiltonian.relation (V19Sat.statement impossible) := by
  intro h
  obtain ⟨s,hs⟩ := V19Sat.reflect _ h
  obtain ⟨i,hi⟩ := hs 0
  cases hi

theorem test_argument {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : V19PadProofNormalize.Secure f) : V19Main.Argument hf suffix :=
  V19Theorems.argument hf suffix recognized

#print axioms recognized
#print axioms test_reduction
#print axioms test_argument

end OwfCommit.VerifierChecks
