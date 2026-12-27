import OwfCommit.Simulation.Implementation.PhaseColumns
import OwfCommit.Simulation.Implementation.PhaseAngles
import OwfCommit.Simulation.Implementation.PhaseToggle

/-! The simulator's phase gate alphabet. Every instruction is a NOT,
CNOT, Toffoli, or an addressed one- or two-wire dyadic phase. -/
namespace OwfCommit.SZKPhaseGates

open ClassicalInteraction Matrix SimulatorCost SZKPhaseColumns SZKPhaseAngles
open SZKPhaseToggle
open scoped Classical
noncomputable section

abbrev Bits (m : ℕ) := Fin m → Bool

inductive Atom (m : ℕ) where
  | toggle : Toggle (Fin m) → Atom m
  | rotate : (level : ℕ) → (wires : List (Fin m)) → wires.length ≤ 2 → Atom m

structure Command (m : ℕ) where
  atom : Atom m
  inverse : Bool := false

/-- The dyadic precision is carried as an integer in the instruction. -/
def Command.level {m : ℕ} (i : Command m) : ℕ :=
  match i.atom with
  | .toggle _ => 0
  | .rotate k _ _ => k

def flip {m : ℕ} (g : Toggle (Fin m)) : Command m := ⟨.toggle g, false⟩

def phase {m : ℕ} (level : ℕ) (wires : List (Fin m)) (arity : wires.length ≤ 2)
    (inverse : Bool := false) : Command m := ⟨.rotate level wires arity, inverse⟩

def Atom.perm {m : ℕ} : Atom m → Equiv.Perm (Bits m)
  | .toggle g => Function.Involutive.toPerm g.apply g.involutive
  | .rotate .. => Equiv.refl _

def Atom.factor {m : ℕ} : Atom m → Bits m → ℂ
  | .toggle _, _ => 1
  | .rotate k wires _, x => if wires.all x then angle k else 1

theorem Atom.unit {m : ℕ} (i : Atom m) (x : Bits m) : i.factor x * star (i.factor x) = 1 := by
  cases i with
  | toggle g => simp [Atom.factor]
  | rotate k wires _ =>
    by_cases b : wires.all x
    · simpa only [Atom.factor, b, ite_true] using angle_unit k
    · simp [Atom.factor, b]

def Command.act {m : ℕ} (i : Command m) (x : Bits m) : Bits m × ℂ :=
  if i.inverse then (i.atom.perm.symm x, star (i.atom.factor (i.atom.perm.symm x)))
  else (i.atom.perm x, i.atom.factor x)

@[simp] theorem act_flip {m : ℕ} (g : Toggle (Fin m)) (x : Bits m) :
    (flip g).act x = (g.apply x,1) := rfl

@[simp] theorem act_phase {m : ℕ} (k : ℕ) (l : List (Fin m)) (h : l.length ≤ 2)
    (x : Bits m) (undo : Bool) :
    (phase k l h undo).act x = (x, if l.all x then (if undo then star (angle k) else angle k) else 1) := by
  cases undo <;> by_cases hit : l.all x <;> simp [Command.act, phase, Atom.perm, Atom.factor, hit]

def evaluate {m : ℕ} : List (Command m) → Bits m → Bits m × ℂ
  | [], x => (x,1)
  | i :: code, x =>
      let first := i.act x
      let rest := evaluate code first.1
      (rest.1, rest.2 * first.2)

theorem evaluate_append {m : ℕ} (a b : List (Command m)) (x : Bits m) :
    evaluate (a ++ b) x =
      let first := evaluate a x
      let rest := evaluate b first.1
      (rest.1, rest.2 * first.2) := by
  induction a generalizing x with
  | nil => simp [evaluate]
  | cons i a ih => simp [evaluate, ih, mul_assoc]

@[simp] theorem evaluate_singleton {m : ℕ} (g : Command m) (x : Bits m) :
    evaluate [g] x = g.act x := by simp [evaluate]

@[simp] theorem evaluate_flips {m : ℕ} (l : List (Toggle (Fin m))) (x : Bits m) :
    evaluate (l.map flip) x = (execute l x,1) := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih => simp [evaluate, execute, ih]

structure Address (w : ℕ) where
  data : ℕ
  bits : ℕ
  width_eq : data * 2^bits = w
  atom : Atom bits

def Address.denote {w : ℕ} (i : Address w) : unitaryGroup (Fin w) ℂ :=
  i.width_eq ▸ wiredUnitary (d := i.data) i.atom.perm i.atom.factor i.atom.unit

/-- Adjoin the elementary addressed gates to the supplied forward machine. -/
def gateSet (G : GateSet) : GateSet where
  Instruction w := G.Instruction w ⊕ Address w
  gate
    | .inl i => G.gate i
    | .inr i => i.denote

def otherStep {G : GateSet} {w : ℕ} (g : Step G w) : Step (gateSet G) w := (.inl g.1,g.2)

@[simp] theorem run_other {G : GateSet} {w : ℕ} (code : List (Step G w)) :
    run (code.map otherStep) = run code := by
  induction code with
  | nil => rfl
  | cons g l ih => simp [run, ih]; rfl

def compileStep (G : GateSet) (d : ℕ) {m : ℕ} (i : Command m) : Step (gateSet G) (d * 2^m) :=
  (.inr ⟨d,m,rfl,i.atom⟩,i.inverse)

def compile (G : GateSet) (d : ℕ) {m : ℕ} (code : List (Command m)) := code.map (compileStep G d)

@[simp] theorem compile_length (G : GateSet) (d : ℕ) {m : ℕ} (code : List (Command m)) :
    (compile G d code).length = code.length := List.length_map _

theorem step_compile (G : GateSet) (d : ℕ) {m : ℕ} (i : Command m) :
    step (compileStep G d i) = wired (fun x => (i.act x).1) (fun x => (i.act x).2) := by
  cases i with
  | mk atom undo =>
    cases undo
    · exact wiredUnitary_val atom.perm atom.factor atom.unit
    · exact wiredUnitary_adjoint atom.perm atom.factor atom.unit

theorem run_compile (G : GateSet) (d : ℕ) {m : ℕ} (code : List (Command m)) :
    run (compile G d code) = wired (fun x => (evaluate code x).1) (fun x => (evaluate code x).2) := by
  induction code with
  | nil => exact wired_one.symm
  | cons g l ih =>
    change run (compile G d l) * step (compileStep G d g) = _
    rw [ih, step_compile, wired_mul]
    rfl

end
end OwfCommit.SZKPhaseGates
