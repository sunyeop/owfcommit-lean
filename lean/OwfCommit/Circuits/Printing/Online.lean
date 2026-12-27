import OwfCommit.Circuits.Printing.Reify

/-!
# Supplying basis bits by a prefix of X gates

Run the given native block without altering any port or address.
The variable request appears only in the preparation prefix. Every
final suffix entry agrees before summing over outcomes.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction Matrix
open CircuitStandardControl (Operations Query bytes length Generated)
open UniformTuringMachine (Polynomial transduces_iff)
open CanonicalCircuit (Packet)
open CircuitBasis (input)
open CHVStartupWirePadding (pairBasis)
open FrontierCircuit (operator operator_eq)
open WordAlgorithmGrowth (self)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {q : ℕ → ℕ} {n p a : ℕ}

def tape (W : Operations q) (v : Message) : Packet := ⟨q v.length,W v.length v.get⟩

theorem tape_time {W : Operations q} (h : Generated W) :
    Polynomial List.length id (fun v => (tape W v).code) := by
  obtain ⟨Λ,I,M,fin,c,k,e⟩ := (transduces_iff CircuitStandardControl.fit).mpr h
  refine ⟨Λ,I,M,fin,c,k,fun v => ?_⟩
  have g := e ⟨v.length,v.get⟩
  simp only [bytes,List.ofFn_get,length] at g
  exact g

variable (B : CircuitStandardControl.Block q)

def back : Writer := ⟨_,tape_time B.generated⟩

theorem seed_blank (n a : ℕ) : Family.seed (fun _ : Fin n => false) a = 0 := by
  have e : Fin.append (fun _ : Fin n => false) (fun _ : Fin a => false) =
      (fun _ : Fin (n+a) => false) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  rw [Family.seed,e]
  exact CircuitBorn.zero_index _

theorem load_entry (x : Bits n) (i : Fin (2^(q n + (n+B.scratch n)))) (j : Fin (2^(q n))) :
    SimulatorCost.run (B.online n x) i (pairBasis (q n) (n+B.scratch n) (j,0)) =
    SimulatorCost.run (B.gate n) i
      (pairBasis (q n) (n+B.scratch n) (j,Family.seed x (B.scratch n))) := by
  have e := congrArg (fun M : RewindCircuit.Rect (2^(q n)) (2^(q n + (n+B.scratch n))) =>
    M i j) (B.exact_run n x)
  simp only [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e
  rw [← seed_blank n (B.scratch n)]
  exact e

theorem blank_port (h : p ≤ q n) (j : Fin (2^p)) (b : Fin (2^a)) :
    port ((Nat.add_assoc p (q n-p) a).symm.trans (congrArg (· + a) (Nat.add_sub_of_le h)))
      j (pairBasis (q n-p) a (0,b)) =
    pairBasis (q n) a (port (Nat.add_sub_of_le h) j 0,b) := by
  rw [port_assoc _ (congrArg (· + a) (Nat.add_sub_of_le h)),
    port_cast (Nat.add_sub_of_le h)]
  rfl

end
end OwfCommit.PrintedCircuit.Static
