import OwfCommit.Circuits.Inverters.InverterEmit
import OwfCommit.Machines.WordAlgorithms.Width
import OwfCommit.Binding.NativeTape

/-!
# Exact simulation of fair-tape preprocessing

A finite chain of classical draws is one uniform tape. The next controller
receives the same concatenation of data and coins. Neither the quantum
wiring nor its enable logic has to depend on the number of draws.
-/
namespace OwfCommit.CircuitInverter

open FairTapeMachine (Code WidthCode append append_cells append_eq)
open UniformInverter (backend)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus)
open PooledInverterSynthesis (Polynomial)
open TwoPhaseCommitment (splitTape)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {d w : ℕ → ℕ}

theorem width_sized (W : WidthCode w) : Sized w :=
  (sized_iff _).mpr (WordAlgorithmWidth.invoke W (WordAlgorithmJoin.fit.mpr (self id))
    (identity id (digits id)))

theorem Sized.add {a b : ℕ → ℕ} (h : Sized a) (k : Sized b) :
    Sized (fun n => a n + b n) :=
  (sized_iff _).mpr (plus (WordAlgorithmJoin.fit.mpr (self id))
    ((sized_iff _).mp h) ((sized_iff _).mp k))

def prepend (W : WidthCode w) (A : Inverter) : Inverter :=
  { A with
    coins := fun n => w n + A.coins n
    coins_uniform := (width_sized W).add A.coins_uniform }

theorem split {α : Type} {a b : ℕ} (F : Bits (a+b) → PMF α) :
    (PMF.uniformOfFintype (Bits (a+b))).bind F =
    (PMF.uniformOfFintype (Bits a)).bind fun x =>
      (PMF.uniformOfFintype (Bits b)).bind fun y => F (append x y) := by
  rw [← PermutationDecoder.map_uniform (splitTape a b).symm,
    NativeTape.Reader.uniform_pair,PMF.bind_map,PMF.bind_bind]
  simp only [PMF.bind_map,append_eq,Function.comp_def]

theorem prepend_run (W : WidthCode w) (A : Inverter) (n : ℕ) (y : Bits (d n)) :
    (prepend W A).run d n y =
      (PMF.uniformOfFintype (Bits (w n))).bind fun z =>
        A.run (fun k => d k + w k) n (append y z) := by
  let F : Message → PMF (Option (Bits n)) := fun u => A.execute (n,u)
  change ((PMF.uniformOfFintype (Bits (w n+A.coins n))).bind fun s =>
    F (List.ofFn y ++ List.ofFn s)) = _
  rw [split]
  apply congrArg (PMF.bind _)
  funext z
  apply congrArg (PMF.bind _)
  funext s
  change F (List.ofFn y ++ List.ofFn (append z s)) = F (List.ofFn (append y z) ++ List.ofFn s)
  rw [append_cells,append_cells,List.append_assoc]

/-- Compile the whole description once. The equality holds on every
classical image, not only on images in the range of the function. -/
def ofCode {d : ℕ → ℕ} : Code backend d → Inverter
  | .call Q => lower Q.machine Q.layout Q.mode
  | .fair _ _ W next => prepend W (ofCode next)

theorem ofCode_run (B : Code backend d) : (ofCode B).run d = B.run := by
  induction B with
  | call Q => exact lower_call Q
  | @fair d w hd hw W next ih =>
    funext n y
    rw [ofCode,prepend_run W _ n y,Code.run_fair]
    rw [ih]

theorem inversion_eq (f : FunctionFamily d) (B : Code backend d) :
    inversionProbability f ((ofCode B).run d) = inversionProbability f B.run := by
  rw [ofCode_run]

theorem OneWay.original {f : FunctionFamily d} (security : OneWay f) (B : Code backend d) :
    Negligible (inversionProbability f B.run) := by
  rw [← inversion_eq f B]
  exact security _

end
end OwfCommit.CircuitInverter
