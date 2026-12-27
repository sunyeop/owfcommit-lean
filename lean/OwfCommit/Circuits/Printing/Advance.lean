import OwfCommit.Circuits.Printing.Form

/-!
# A gate-list printer on the public clock alone

The width, the two register sizes and every gate are determined before
the input contents or even the packet length become available.
-/
namespace OwfCommit.PrintedCircuit.Static

open CanonicalCircuit (readCircuit)
open UniformTuringMachine (Polynomial)
open CircuitFeedforward (poly_iff)
open CircuitBasis (publicFits)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPair (pack)
open StackProgramUnary (ones)
open CircuitAdaptiveSource (request)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 3100

variable {X : Type} (F : Family) (r : X → ℕ) (u : X → Message)

/--
A printer given only the unary clock produces the register sizes and gate
list. The public word length is itself a computable function of that
clock.
-/
structure Advance : Prop where
  ready : ∃ (b : ℕ → ℕ) (s : ℕ → Message),
    Computes id (digits id) (digits b) ∧
    Polynomial id ones (fun n => pack (F.data (b n)) (pack (F.work (b n)) (s n))) ∧
    Poly id (fun n => F.size (b n)) ∧
    (∀ x, (u x).length = b (r x)) ∧
    ∀ x, readCircuit (s (r x)) = some ⟨_,F.device (u x).length⟩

variable {F r u}

theorem advance (H : F.Uniform) {b : ℕ → ℕ} (B : Computes id (digits id) (digits b))
    (L : ∀ x, (u x).length = b (r x)) : Advance F r u := by
  obtain ⟨s,p,h⟩ := H.printed
  have t := WordAlgorithmJoin.size publicFits B
  refine ⟨⟨b,s ∘ b,B,?_,H.bounded.compose (a := b) t,L,?_⟩⟩
  · exact (poly_iff publicFits).mpr
      (B.seq ((((poly_iff publicFits).mp p).restrict b).raise t))
  · intro x
    rw [L]
    exact h _

/--
Equal clocks force equality of input lengths and of the corresponding
circuits, including their widths.
-/
theorem Advance.same (A : Advance F r u) (x y : X) (h : r x = r y) :
    (u x).length = (u y).length ∧
    (⟨_,F.device (u x).length⟩ : (n : ℕ) × Cslib.Quantum.Circuit n) = ⟨_,F.device (u y).length⟩ := by
  obtain ⟨_,_,_,_,_,e,_⟩ := A.ready
  rw [e x,e y,h]
  exact ⟨rfl,rfl⟩

theorem boot_ready (H : F.Uniform) : Advance F id request := by
  have B := plus publicFits (identity id (digits id)) (number publicFits 3)
  apply advance H B
  intro n
  simp [request,SharedOpeningProgram.Query.encode,GateStream.unary]

end
end OwfCommit.PrintedCircuit.Static
