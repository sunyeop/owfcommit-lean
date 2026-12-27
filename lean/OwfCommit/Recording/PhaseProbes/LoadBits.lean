import OwfCommit.Recording.PhaseProbes.Uniform
import OwfCommit.Circuits.Wiring.Commands

/-! A data prefix remains unchanged while a blank suffix receives an
arbitrary list of Boolean literals and copies of prefix wires. Repeated
addresses are allowed, including a completely empty input register. -/
namespace OwfCommit.PhaseProbeLoad
open StackProgramCode FiniteGateSet SimulatorCost Matrix
open VerifierInputWalk (Steps)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {d m n : ℕ}

abbrev Address (d : ℕ) := Bool ⊕ Fin d

def read (a : Address d) (x : Bits d) := Sum.elim id x a

def code : Address d → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr j => j.val+2

def packet (address : Fin m → Address d) (x : Bits d) : Word :=
  List.ofFn (fun i => read (address i) x)

theorem separate (j : Fin d) (i : Fin n) : Fin.castAdd n j ≠ Fin.natAdd d i := by
  intro e
  have := congrArg Fin.val e
  simp only [Fin.val_castAdd,Fin.val_natAdd] at this
  omega

def copy (i : Fin n) : Address d → Steps (d+n)
  | .inl false => []
  | .inl true => [stepOf (.x (Fin.natAdd d i)) false]
  | .inr j => [stepOf (.cnot (Fin.castAdd n j) (Fin.natAdd d i) (separate j i)) false]

def load (address : Fin n → Address d) : Steps (d+n) :=
  (List.finRange n).flatMap fun i => copy i (address i)

variable (address : Fin n → Address d) (x : Bits d)

def state (l : List (Fin n)) : Bits (d+n) :=
  Fin.append x (fun i => if i ∈ l then false else read (address i) x)

theorem next (i : Fin n) (l : List (Fin n)) (fresh : i ∉ l) :
    Function.update (state address x (i::l)) (Fin.natAdd d i) (read (address i) x) =
      state address x l := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [Function.update_of_ne (separate k i),state]
  · by_cases h : k = i
    · subst k
      simp [state,fresh]
    · simp [state,h]

theorem step_at (i : Fin n) (l : List (Fin n)) (fresh : i ∉ l) (rest : Steps (d+n))
    (a : Fin (2^(d+n))) :
    run (copy i (address i) ++ rest) a (basis _ (state address x (i::l))) =
      run rest a (basis _ (state address x l)) := by
  have e := next address x i l fresh
  have z : state address x (i::l) (Fin.natAdd d i) = false := by simp [state]
  have b (j : Fin d) : state address x (i::l) (Fin.castAdd n j) = x j := by simp [state]
  cases h : address i with
  | inl v =>
    cases v
    · rw [h] at e
      change Function.update (state address x (i::l)) (Fin.natAdd d i) false = _ at e
      rw [← z,Function.update_eq_self] at e
      simp [copy,e]
    · rw [h] at e
      change Function.update (state address x (i::l)) (Fin.natAdd d i) true = _ at e
      simp only [copy,List.cons_append,List.nil_append]
      rw [run,Matrix.mul_apply,← (basis (d+n)).sum_comp]
      simp [x_entry,z,mul_ite,e]
  | inr j =>
    rw [h] at e
    change Function.update (state address x (i::l)) (Fin.natAdd d i) (x j) = _ at e
    simp only [copy,List.cons_append,List.nil_append]
    rw [run,Matrix.mul_apply,← (basis (d+n)).sum_comp]
    simp [cnot_entry,z,b,mul_ite,e]

theorem progress (l : List (Fin n)) (no : l.Nodup) (a : Fin (2^(d+n))) :
    run (l.flatMap (fun i => copy i (address i))) a (basis _ (state address x l)) =
      if a = basis _ (state address x []) then 1 else 0 := by
  induction l with
  | nil => simp [run,Matrix.one_apply]
  | cons i l ih =>
    rw [List.flatMap_cons,step_at address x i l (List.nodup_cons.mp no).1]
    exact ih (List.nodup_cons.mp no).2

def blank (x : Bits d) (n : ℕ) : Bits (d+n) := Fin.append x (fun _ => false)

theorem load_entry (a : Fin (2^(d+n))) :
    run (load address) a (basis _ (blank x n)) =
      if a = basis _ (Fin.append x (fun i => read (address i) x)) then 1 else 0 := by
  simpa [load,state,blank] using progress address x (List.finRange n) (List.nodup_finRange n) a

end
end OwfCommit.PhaseProbeLoad
