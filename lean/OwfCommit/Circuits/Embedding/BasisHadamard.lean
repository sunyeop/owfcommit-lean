import OwfCommit.Circuits.Embedding.BasisPrepare

/-!
# Fair bits inside the same fixed quantum word

Initialise the c wires following the classical image by Hadamard gates.
The equation retains the label of each draw and every input data column
before measurement, even for an empty coin register.
-/
namespace OwfCommit.CircuitBasis

open Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open SimulatorCoinsInitWord (draw)
open FairTapeMachine (append append_cells)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus)
open VerifierInputList (Commands)
open GateStream (rawStep)
open ProverResponseLaw (insert)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def hadamards (q m c a : ℕ) : Steps (q+((m+c)+a)) :=
  draw (q+((m+c)+a)) (q+m) c

theorem hadamards_length (q m c a : ℕ) :
    (hadamards q m c a).length ≤ c :=
  SimulatorCoinsInitWord.draw_length c

theorem hadamards_uniform {X : Type} {r q m c a : X → ℕ} {u : X → Message}
    (F : Fits r u) (Q : Computes r u (digits q)) (I : Computes r u (digits m))
    (C : Computes r u (digits c)) (A : Computes r u (digits a)) :
    Commands r u (fun i => (hadamards (q i) (m i) (c i) (a i)).map rawStep) :=
  SimulatorCoinsInitCommands.uniform F (plus F Q (plus F (plus F I C) A)) (plus F Q I) C

theorem hadamards_matrix (q c a : ℕ) {m : ℕ} (x : Bits m) :
    run (hadamards q m c a) * insert (input q a (append x (fun _ : Fin c => false))) =
      ∑ z : Bits c, (invSqrtTwo ^ c : ℂ) • insert (input q a (append x z)) := by
  have h := SimulatorCoinsInit.start_eq (header := []) (b := q+m) (c := c)
    (input q a (append x (fun _ : Fin c => false))) (fun z => input q a (append x z))
    (fun i => List.ofFn ((basis q).symm i) ++ List.ofFn x) (List.replicate a false)
    (fun _ => by rw [List.length_append,List.length_ofFn,List.length_ofFn])
    (fun i => by simp only [input_desc,append_cells,List.ofFn_const,List.length_nil,
      Nat.zero_add,List.append_assoc])
    (fun z i => by simp only [input_desc,append_cells,List.append_nil,List.append_assoc])
  simpa only [hadamards,SimulatorCoinsInit.init,SimulatorCoinsInitWord.write,List.length_nil,
    List.finRange_zero,List.flatMap_nil,List.nil_append,Nat.add_zero] using h

/-- An arbitrary subsequent quantum word acts on a coherent uniform sum
over the classical tapes, with no intermediate measurement. -/
theorem hadamards_continue (q c a : ℕ) {m : ℕ} (x : Bits m) (w : Steps (q+((m+c)+a))) :
    run (hadamards q m c a ++ w) * insert (input q a (append x (fun _ : Fin c => false))) =
      ∑ z : Bits c, (invSqrtTwo ^ c : ℂ) • (run w * insert (input q a (append x z))) := by
  rw [run_append,Matrix.mul_assoc,hadamards_matrix,Matrix.mul_sum]
  simp only [Matrix.mul_smul]

end
end OwfCommit.CircuitBasis
