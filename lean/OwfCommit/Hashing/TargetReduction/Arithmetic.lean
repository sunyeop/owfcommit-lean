import OwfCommit.Machines.WordAlgorithms.Width

/-! Closure of the metered width programs under elementary arithmetic used by the public hash layout. -/
namespace OwfCommit.TargetReductionArithmetic

open WordAlgorithmGrowth FairTapeMachine
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {f g : ℕ → ℕ}

def constCode (a : ℕ) : WidthCode (fun _ => a) where
  program := .literal a
  result _ := rfl
  polynomial := const id (a+1)

def unary : WidthCode (fun n => n) where
  program := .input
  result _ := rfl
  polynomial := (self id).add (const _ 1)

theorem bound (c : WidthCode f) : Poly id (fun n => (c.program.execute n).1) := by
  simp only [c.result]
  exact HonestImplementationWidth.polynomial c

theorem clock (c : WidthCode f) : Poly id (fun n => (c.program.execute n).2) := c.polynomial

def add (c : WidthCode f) (d : WidthCode g) : WidthCode (fun n => f n + g n) where
  program := .add c.program d.program
  result n := congrArg₂ Nat.add (c.result n) (d.result n)
  polynomial := ((((clock c).add (clock d)).add (bound c)).add (bound d)).add (const id 1)

def mul (c : WidthCode f) (d : WidthCode g) : WidthCode (fun n => f n * g n) where
  program := .mul c.program d.program
  result n := congrArg₂ Nat.mul (c.result n) (d.result n)
  polynomial := ((clock c).add (clock d)).add
    (((bound c).add (const id 1)).mul ((bound d).add (const id 1)))

def sub (c : WidthCode f) (d : WidthCode g) : WidthCode (fun n => f n - g n) where
  program := .sub c.program d.program
  result n := congrArg₂ Nat.sub (c.result n) (d.result n)
  polynomial := ((((clock c).add (clock d)).add (bound c)).add (bound d)).add (const id 1)

def power (c : WidthCode f) : ∀ k : ℕ, WidthCode (fun n => (f n)^k)
  | 0 => by simpa only [pow_zero] using constCode 1
  | k+1 => by simpa only [pow_succ] using mul (power c k) c

def logTwo (c : WidthCode f) : WidthCode (fun n => Nat.clog 2 (f n)) where
  program := .log2 c.program
  result n := by simp [WidthProgram.execute]
  polynomial := (clock c).add (((const id 3).mul (((bound c).add (const id 1)).pow 2)).mono
    fun _ => WidthProgram.log_cost _)

end
end OwfCommit.TargetReductionArithmetic
