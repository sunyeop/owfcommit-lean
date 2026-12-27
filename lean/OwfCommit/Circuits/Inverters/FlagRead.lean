import OwfCommit.Circuits.Uniform.Canonical

/-!
# A success flag followed by a candidate preimage

A `TM0` printer on unary `n` writes a width and a legal gate sequence. The
image starts at wire zero and the remaining wires start at zero. Measure the
first `n+1` wires. The leading bit indicates success and the next `n` bits
encode the candidate. This includes `n = 0`.
-/
namespace OwfCommit.FlaggedInverter

open CanonicalCircuit (Family field)
open Cslib.Quantum (Circuit inputState)
open FiniteGateSet (basis)
open UniformInverter (Readout)
open CircuitBasis (ports front)

open private OwfCommit.FrontierCircuit.Family.project from OwfCommit.Circuits.Frontier.Input

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {d : ℕ → ℕ}

/--
A uniform family whose output register fits the flag and all candidate
bits at every parameter.
-/
structure Flagged (d : ℕ → ℕ) where
  body : Family d
  room : ∀ n, n+1 ≤ body.width n

/--
A zero flag gives `none`. A one flag returns the candidate, including the
empty word when `n = 0`.
-/
def read {n : ℕ} (v : Bits (n+1)) : Option (Bits n) :=
  if v 0 then some (fun j => v j.succ) else none

def Flagged.bits (A : Flagged d) (n : ℕ) (y : Bits (d n)) :=
  (Circuit.measure (A.body.circuit n) (inputState (A.body.width n) (List.ofFn y))).map
    (field 0 (show 0 + (n+1) ≤ A.body.width n by simpa using A.room n))

def Flagged.run (A : Flagged d) : InverterLaw d := fun n y =>
  (A.bits n y).map read

variable (B : FrontierCircuit.Family d)

theorem inside (n : ℕ) : 0 + (n+1) ≤ B.wires n := by
  have := B.range n
  unfold FrontierCircuit.Family.wires FrontierCircuit.width
  omega

def reservedBits (n : ℕ) (y : Bits (d n)) :=
  (Circuit.measure (B.circuit n) (B.initial n y)).map (field 0 (inside B n))

def reserved : InverterLaw d := fun n y => (reservedBits B n y).map read

private theorem projection (n : ℕ) (j : Fin (2^B.wires n)) :
    read (field 0 (inside B n) ((basis (B.wires n)).symm j)) =
      (Readout.mk 0 1).read n (B.data n)
        (front (B.data n) (ports d B.reserve n) (B.ancilla n) j) := by
  have m := B.range n
  have ok : (Readout.mk 0 1).Fits n (B.data n) := by
    unfold Readout.Fits
    dsimp only
    omega
  let z := (basis (B.data n)).symm (front (B.data n) (ports d B.reserve n) (B.ancilla n) j)
  let v := field 0 (inside B n) ((basis (B.wires n)).symm j)
  have pr (i : Fin (n+1)) : v i = z (Fin.castLE m i) := by
    have e := OwfCommit.FrontierCircuit.Family.project (B.data n)
      (ports d B.reserve n) (B.ancilla n) j (Fin.castLE m i)
    apply Eq.trans _ e
    exact congrArg ((basis (B.wires n)).symm j) (Fin.ext (Nat.zero_add i.val))
  rw [Readout.read,dite_eq_left ok]
  change read v = if z (Fin.castLE m (0 : Fin (n+1))) then
    some (fun i : Fin n => z ⟨1+i.val,by omega⟩) else none
  simp only [read,pr]
  split
  · congr 1
    funext i
    exact congrArg z (Fin.ext (Nat.add_comm i.val 1))
  · rfl

theorem reserved_eq : reserved B = B.toStandard.run := by
  funext n y
  rw [reserved,reservedBits,B.measure,PMF.map_comp,PMF.map_comp]
  change (B.joint n y).map _ =
    (B.joint n y).map ((Readout.mk 0 1).read n (B.data n) ∘
      front (B.data n) (ports d B.reserve n) (B.ancilla n))
  exact congrArg (B.joint n y).map (funext (projection B n))

theorem ofStandard_eq (A : CircuitStandard.Circuit d) (h : ∀ n, n+1 ≤ A.data n)
    (port : A.readout = ⟨0,1⟩) :
    reserved (FrontierCircuit.Family.ofStandard A h) = A.run := by
  rw [reserved_eq]
  funext n y
  unfold CircuitStandard.Circuit.run
  rw [FrontierCircuit.Family.roundtrip,port]
  rfl

end
end OwfCommit.FlaggedInverter
