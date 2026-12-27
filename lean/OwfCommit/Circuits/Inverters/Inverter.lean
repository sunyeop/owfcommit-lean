import OwfCommit.Circuits.Simulation.Born
import OwfCommit.Circuits.GateLists.BooleanLayout
import OwfCommit.Circuits.Simulation.SimulatorAccess

/-!
# Length-uniform fixed-wiring inverters

Public unary size alone determines the number of independent fair bits,
the qubit count and the depth. The image and random bits enter as data
on classical input wires. A length-generated NAND network sets the enable
bit of each fixed location. All quantum wires start at zero. A final
computational-basis measurement reads a flag and a consecutive candidate
field. An absent or malformed output counts as failure.
-/
namespace OwfCommit.CircuitInverter

open WordAlgorithmCalc WordAlgorithmGrowth
open StackProgramUnary (ones)
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pack)
open CircuitBoolean (Direct)
open CircuitGates (Circuit)
open CircuitSimulatorMask (UniformAccess request)
open UniformInverter (Readout)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def Sized (w : ℕ → ℕ) : Prop := ∃ f, Direct f ∧ ∀ n, f (ones n) = ones (w n)

theorem sized_iff (w : ℕ → ℕ) :
    Sized w ↔ Computes id (digits id) (digits w) := by
  constructor
  · rintro ⟨f,h,e⟩
    have k := h.uniform.computes.restrict (digits (id : ℕ → ℕ))
    exact (k.raise (WordAlgorithmJoin.fit.mpr (self _))).output e
  · intro h
    have len : (fun n : ℕ => (ones n).length) = id := by funext n; simp [ones]
    obtain ⟨f,k,e⟩ := CircuitSimulatorMask.extension (u := ones) (v := digits w) (by rw [len]; exact h)
    exact ⟨f,k.direct,e⟩

theorem Sized.poly {w : ℕ → ℕ} (H : Sized w) : Poly id w :=
  WordAlgorithmJoin.size (WordAlgorithmJoin.fit.mpr (self _)) ((sized_iff w).mp H)

theorem Sized.invoke {w : ℕ → ℕ} (H : Sized w) {X : Type} {r n : X → ℕ} {u : X → Message}
    (input : Fits r u) (N : Computes r u (digits n)) : Computes r u (digits fun x => w (n x)) :=
  N.seq ((((sized_iff w).mp H).restrict n).raise (WordAlgorithmJoin.size input N))

/-- The payload is the concatenation of image and coins in that order. -/
abbrev Input := ℕ × Message

def query (x : Input) := pack x.1 x.2

structure Inverter where
  coins : ℕ → ℕ
  qubits : ℕ → ℕ
  sweeps : ℕ → ℕ
  layout : Readout
  circuit : ∀ x : Input, Circuit (qubits x.1)
  fixed : ∀ x, (circuit x).depth = sweeps x.1
  coins_uniform : Sized coins
  qubits_uniform : Sized qubits
  sweeps_uniform : Sized sweeps
  controller : ∃ f, Direct f ∧ ∀ x (k : Fin (circuit x).depth) (g : FiniteGateSet.Local (qubits x.1)) (b : Bool),
    f (request (query x) k.val g b) = [(circuit x).enabled k g b]

namespace Inverter
variable (A : Inverter)

theorem access : UniformAccess query A.circuit := by
  obtain ⟨f,h,E⟩ := A.controller
  exact ⟨f,h.uniform,E⟩

def execute (x : Input) : PMF (Option (Bits x.1)) :=
  (CircuitBorn.born (A.circuit x)).map (A.layout.read x.1 (A.qubits x.1))

def run (d : ℕ → ℕ) : InverterLaw d := fun n y =>
  (PMF.uniformOfFintype (Bits (A.coins n))).bind fun z =>
    A.execute (n,List.ofFn y ++ List.ofFn z)

def sites (n : ℕ) := A.sweeps n * (10 * (A.qubits n + 1)^3)

theorem site_bound (x : Input) : (A.circuit x).size ≤ A.sites x.1 := by
  simpa only [sites,A.fixed] using (A.circuit x).size_le

theorem polynomial : Poly id (fun n => A.coins n + A.qubits n + A.sites n) :=
  (A.coins_uniform.poly.add A.qubits_uniform.poly).add (A.sweeps_uniform.poly.mul
    ((const _ 10).mul ((A.qubits_uniform.poly.add (const _ 1)).pow 3)))

end Inverter

def OneWay {d : ℕ → ℕ} (f : FunctionFamily d) : Prop :=
  ∀ A : Inverter, Negligible (inversionProbability f (A.run d))

end
end OwfCommit.CircuitInverter
