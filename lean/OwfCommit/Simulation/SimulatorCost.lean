import OwfCommit.Simulation.RewindCircuit
import OwfCommit.Arguments.Soundness.SequentialSoundness
import OwfCommit.Arguments.Graph.HamiltonianProtocol

/-!
# Gate count and running time of the rewind simulator

The rewind uses the forward dilation twice, its adjoint once and each phase circuit once.
Polynomial bounds on these lists and the overhead per round give a polynomial clock for the
repeated simulator, independent of the reference dimension.
-/
namespace OwfCommit.SimulatorCost

open RewindCircuit Matrix HamiltonianProtocol SequentialSoundness
noncomputable section

/-- The machine supplies its elementary gates (including their wire
    locations). A backward instruction applies the adjoint of the same gate. -/
structure GateSet where
  Instruction : ℕ → Type
  gate : ∀ {w}, Instruction w → unitaryGroup (Fin w) ℂ

abbrev Step (G : GateSet) (w : ℕ) := G.Instruction w × Bool

def step {G w} (s : Step G w) : Operator w :=
  if s.2 then (G.gate s.1).valᴴ else (G.gate s.1).val

def run {G w} : List (Step G w) → Operator w
  | [] => 1
  | g :: rest => run rest * step g

theorem run_append {G w} (a b : List (Step G w)) : run (a ++ b) = run b * run a := by
  induction a with
  | nil => simp [run]
  | cons g a ih => simp [run,ih,Matrix.mul_assoc]

def backward {G w} (L : List (Step G w)) : List (Step G w) :=
  L.reverse.map fun g => (g.1,!g.2)

theorem run_backward {G w} (L : List (Step G w)) : run (backward L) = (run L)ᴴ := by
  induction L with
  | nil => simp [backward,run]
  | cons g L ih =>
    rw [show backward (g::L) = backward L ++ [(g.1,!g.2)] by simp [backward],run_append,run,run,
      one_mul,ih,run,conjTranspose_mul]
    cases g with
    | mk a b => cases b <;> simp [step]

theorem run_unitary {G w} (L : List (Step G w)) : run L * (run L)ᴴ = 1 := by
  have elementary (g : Step G w) : step g * (step g)ᴴ = 1 := by
    obtain ⟨op,b⟩ := g
    cases b
    · exact Unitary.coe_mul_star_self (G.gate op)
    · simpa only [step,ite_true,conjTranspose_conjTranspose] using
        (show (G.gate op).valᴴ * (G.gate op).val = 1 from Unitary.coe_star_mul_self _)
  induction L with
  | nil => simp [run]
  | cons g rest ih =>
    simp only [run,conjTranspose_mul]
    calc
      _ = run rest * (step g * (step g)ᴴ) * (run rest)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [elementary,Matrix.mul_one,ih]

structure Code (G : GateSet) {d} (C : Circuit d) where
  dilation : List (Step G (d*C.workspace))
  matchPhase : List (Step G (d*C.workspace))
  zeroPhase : List (Step G (d*C.workspace))
  forward_eq : run dilation * C.Z = C.forward
  match_eq : run matchPhase = 1 + (Complex.I-1) • C.M
  zero_eq : run zeroPhase = 1 + (Complex.I-1) • (C.Z * C.Zᴴ)

def Code.word {G d C} (K : Code (d := d) G C) :=
  K.dilation ++ K.matchPhase ++ backward K.dilation ++ K.zeroPhase ++ K.dilation

theorem Code.denotes {G d C} (K : Code (d := d) G C) : run K.word * C.Z = C.rewind := by
  let α := Complex.I-1
  have phase (U : Operator (d*C.workspace)) (hu : U * Uᴴ = 1) :
      U * (1 + α • (C.Z * C.Zᴴ)) * Uᴴ =
        1 + α • ((U*C.Z) * (U*C.Z)ᴴ) := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hu,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  let U := run K.dilation
  let Q := 1 + α • C.M
  let T := 1 + α • (C.Z * C.Zᴴ)
  simp only [word,run_append,run_backward,K.match_eq,K.zero_eq]
  change U * (T * (Uᴴ * (Q * U))) * C.Z = C.U * T * C.Uᴴ * Q * C.forward
  calc
    _ = (U*T*Uᴴ) * Q * (U*C.Z) := by simp only [Matrix.mul_assoc]
    _ = (1+α • (C.forward*C.forwardᴴ)) * Q * C.forward := by rw [phase _ (run_unitary _),K.forward_eq]
    _ = _ := by rw [phase _ (show C.U * C.Uᴴ = 1 from Unitary.coe_mul_star_self C.dilation)]; rfl

theorem Code.length {G d C} (K : Code (d := d) G C) :
    K.word.length = 3*K.dilation.length + K.matchPhase.length + K.zeroPhase.length := by
  simp only [word,List.length_append,backward,List.length_map,List.length_reverse]
  omega

/-- The reference is inaccessible to the algorithm. The input bound uses
    the number of private qubits, the security parameter and public graph size. -/
def size (n h d : ℕ) := n + h + Nat.clog 2 d + 1

abbrev Family (Simulator : Type) :=
  Simulator → (n h : ℕ) → Graph h → (d : ℕ) → Fin (logSquaredRounds n) → Circuit d

/-- The supplied machine clock includes uniform gate generation, initialized
    work qubits, measurements, final response processing and classical control.
    Only the forward dilation and the two phase circuits are repeated below. -/
structure Accounting {Verifier Simulator : Type} (G : GateSet) (compile : Verifier → Simulator)
    (family : Family Simulator) where
  code : ∀ A n h g d i, Code G (family (compile A) n h g d i)
  overhead : Verifier → (n h : ℕ) → Graph h → (d : ℕ) → Fin (logSquaredRounds n) → ℕ
  clock : Simulator → (n h : ℕ) → Graph h → ℕ → ℕ
  bounds : ∀ A, ∃ c k : ℕ, ∀ n h g d i, let C := code A n h g d i
    overhead A n h g d i + C.dilation.length + C.matchPhase.length + C.zeroPhase.length ≤ c * size n h d ^ k
  counts : ∀ A n h g d, clock (compile A) n h g d ≤
    ∑ i, (overhead A n h g d i + (code A n h g d i).word.length)

def Polynomial {Verifier Simulator : Type} (compile : Verifier → Simulator)
    (clock : Simulator → (n h : ℕ) → Graph h → ℕ → ℕ) :=
  ∀ A, ∃ c k : ℕ, ∀ n h g d, clock (compile A) n h g d ≤ c * size n h d ^ k

theorem Accounting.polynomial {V S G compile family} (K : Accounting (Verifier := V) (Simulator := S)
    G compile family) : Polynomial compile K.clock := by
  intro A
  obtain ⟨c,k,hc⟩ := K.bounds A
  refine ⟨3*c,2+k,fun n h g d => ?_⟩
  let t := size n h d
  have hn : n+1 ≤ t := by dsimp [t,size]; omega
  have hr : logSquaredRounds n ≤ t^2 := (logSquaredRounds_le n).trans (Nat.pow_le_pow_left hn 2)
  calc
    _ ≤ _ := K.counts A n h g d
    _ ≤ ∑ _ : Fin (logSquaredRounds n), (3*(c*t^k)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Code.length]
      have bound := hc n h g d i
      change _ ≤ c*t^k at bound
      omega
    _ = logSquaredRounds n * (3*(c*t^k)) := by simp
    _ ≤ t^2 * (3*(c*t^k)) := Nat.mul_le_mul_right _ hr
    _ = _ := by rw [pow_add]; ring

end
end OwfCommit.SimulatorCost
