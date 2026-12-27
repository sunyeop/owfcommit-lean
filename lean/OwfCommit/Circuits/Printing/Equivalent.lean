import OwfCommit.Circuits.Printing.Reverse

/-!
# Two descriptions of a family of quantum channels

For each public word the private input occupies a specified prefix. A dynamic
printer receives the word itself. A length-uniform printer receives only its
unary length, and the circuit takes the word on basis wires. Both use the
same gate alphabet and discard the extra wires.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CanonicalCircuit (readCircuit Packet readCircuit_iff)
open UniformTuringMachine (Polynomial)
open FrontierCircuit (alphabet)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

/--
A target transformation for each public word and reference dimension,
specified on arbitrary joint operators.
-/
abbrev Law (p : Message → ℕ) :=
  ∀ v, ∀ r, JointOperator (2^p v) r → JointOperator (2^p v) r

variable {p : Message → ℕ} (T : Law p)

/--
A polynomial-time printer chooses the circuit from the entire public word.
It may also choose the number of clean work qubits.
-/
def Dynamic : Prop :=
  ∃ f : Message → Message, Polynomial List.length id f ∧
    ∀ v, ∃ (a : ℕ) (C : Circuit (p v+a)),
      readCircuit (f v) = some ⟨p v+a,C⟩ ∧ Circuit.IsOver alphabet C ∧
      ∀ r ρ, (channel (p v) a C).branch () ρ = T v r ρ

/--
One polynomially bounded uniform family works for every public word. The
word's contents enter the circuit as a basis input.
-/
def ByLength : Prop :=
  ∃ F : Family, F.Uniform ∧ ∀ v, p v ≤ F.data v.length ∧
    ∀ r ρ, F.apply v ρ = some (T v r ρ)

/--
The two printer conventions realize the same transformations. Equality
holds on every joint operator before any output statistic is selected.
-/
theorem dynamic_iff_by_length : Dynamic T ↔ ByLength T := by
  constructor
  · rintro ⟨f,t,g⟩
    let W : Writer := ⟨f,t⟩
    obtain ⟨F,h⟩ := compile W
    refine ⟨F,h.uniform,fun v => ?_⟩
    obtain ⟨a,C,e,_,r⟩ := g v
    refine ⟨?_,fun k ρ => (h.native v C e ρ).trans (congrArg some (r k ρ))⟩
    have b : (f v).length ≤ F.data v.length := h.port v
    obtain ⟨P,s,u⟩ := readCircuit_iff.mp e
    have d : p v+a = P.width := congrArg Sigma.fst u
    rw [s] at b
    have z := P.size.trans b
    omega
  · rintro ⟨F,t,g⟩
    obtain ⟨W,h⟩ := reverse F t
    refine ⟨W.output,W.time,fun v => ?_⟩
    obtain ⟨a,z⟩ := g v
    obtain ⟨w,e,_⟩ := h v _ a
    let P := (⟨p v+F.extra v.length (p v),w⟩ : Packet)
    have u : readCircuit (W.output v) = some P.placed := readCircuit_iff.mpr ⟨P,e,rfl⟩
    refine ⟨F.extra v.length (p v),P.circuit,u,P.fixed,?_⟩
    intro r ρ
    have j := (h.joint v a ρ).trans (z r ρ)
    rw [runAll,parse,u,Option.bind_some,Packet.placed,alignAll_eq,Option.map_some,
      Option.map_some] at j
    exact Option.some.inj j

end
end OwfCommit.PrintedCircuit.Static
