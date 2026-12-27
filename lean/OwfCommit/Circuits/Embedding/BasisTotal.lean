import OwfCommit.Circuits.Embedding.BasisTotalLaw

/-!
# Uniform implementation of total candidate readout

Add one wire and one X gate. Both the resulting full gate list and all
widths are generated from the unary security parameter. The equality
holds before choosing an encoding of the classical input register.
-/
namespace OwfCommit.CircuitBasis

open UniformWordMachine (Machine)
open CircuitInverter (Sized sized_iff)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmRelease (literal)
open WordAlgorithmTable (Given)
open GateArithmeticTable (room index)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {d : ℕ → ℕ} (B : Family d)

namespace Total

theorem uniform {X : Type} {r q s : X → ℕ} {u : X → Message}
    (w : ∀ x, Steps (q x+s x)) (F : Fits r u)
    (Q : Computes r u (digits q)) (S : Computes r u (digits s))
    (W : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => (word (q x) (s x) (w x)).map rawStep) := by
  have count := plus F Q S
  have R := room F count
  have table : Given r u (fun x => q x + s x) (fun x j => ones (shift (q x) (s x) j).val) :=
    plus R (number R 1) (index F count)
  have shifted := CircuitWiringCommands.commands (fun x => shift (q x) (s x)) w F
    count (plus F (plus F (number F 1) Q) S) table W
  have X₀ := GateStreamCodeCommands.x (f := fun _ => false) F (literal F [false]) (number F 0)
  exact GateStreamCodeCommands.cons F X₀ shifted

def routed (n : ℕ) : Steps (1+B.data n+(ports d B.reserve n + B.ancilla n)) :=
  word (B.data n) (ports d B.reserve n + B.ancilla n) (B.word n)

theorem assemble :
    ∃ M : Machine, ∀ n, Outputs M n (ones n)
      (describe (d n) (B.reserve n) (1+B.data n) (B.ancilla n) (routed B n)) := by
  obtain ⟨D,C,Q,A,W⟩ := B.fields
  have total : Sized (fun n : ℕ => 1+B.data n) := (sized_iff _).mpr
    (plus publicFits (number publicFits 1) ((sized_iff _).mp Q))
  have S := (ports_sized D C).add A
  exact write (routed B) D C total A
    (uniform B.word publicFits ((sized_iff _).mp Q) ((sized_iff _).mp S) W)

end Total

def totalFamily : Family d where
  reserve := B.reserve
  data n := 1+B.data n
  ancilla := B.ancilla
  readout := Total.layout
  word := Total.routed B
  writer := (Total.assemble B).choose
  emits := (Total.assemble B).choose_spec

theorem total_cost :
    (totalFamily B).readout = ⟨0,2⟩ ∧ (totalFamily B).reserve = B.reserve ∧
      (totalFamily B).ancilla = B.ancilla ∧ Poly id (totalFamily B).cost ∧
      ∀ n, ((totalFamily B).word n).length = (B.word n).length+1 ∧
        (totalFamily B).wires n = 1+B.wires n := by
  refine ⟨rfl,rfl,rfl,(totalFamily B).polynomial,fun n => ⟨?_,?_⟩⟩
  · exact Total.length (B.data n) (ports d B.reserve n + B.ancilla n) (B.word n)
  · exact Nat.add_assoc 1 (B.data n) (ports d B.reserve n + B.ancilla n)

/-- The payload can be supplied in any encoding, including the bare
image with all other input wires set to zero. -/
theorem total_distribution (n : ℕ) (x : Bits (ports d B.reserve n)) :
    ((born ((totalFamily B).data n) ((totalFamily B).ancilla n) x ((totalFamily B).word n)).map
      (front ((totalFamily B).data n) (ports d (totalFamily B).reserve n)
        ((totalFamily B).ancilla n))).map
      ((totalFamily B).readout.read n ((totalFamily B).data n)) =
    ((born (B.data n) (B.ancilla n) x (B.word n)).map
      (front (B.data n) (ports d B.reserve n) (B.ancilla n))).map (totalRead n (B.data n)) :=
  Total.distribution n (B.data n) (ports d B.reserve n) (B.ancilla n) x (B.word n)

theorem total_run (n : ℕ) (y : Bits (d n)) :
    (totalFamily B).run n y =
      ((born (B.data n) (B.ancilla n) (B.initial n y) (B.word n)).map
        (front (B.data n) (ports d B.reserve n) (B.ancilla n))).map (totalRead n (B.data n)) :=
  total_distribution B n (B.initial n y)

end
end OwfCommit.CircuitBasis
