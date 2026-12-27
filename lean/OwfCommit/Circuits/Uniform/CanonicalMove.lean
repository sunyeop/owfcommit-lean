import OwfCommit.Circuits.Uniform.CanonicalUniform
import OwfCommit.Circuits.Interactions.Exchange

/-!
# Port relocation preserves the joint measurement distribution

All output wires, including spectators, are covered by the first
identity. The second identity projects to the requested output bits.
-/
namespace OwfCommit.CanonicalCircuit.Layout

open CircuitExchange (action involutive)
open VerifierInputWalk (Steps)
open CircuitWiring (rename)
open Cslib.Quantum (Circuit)
open FrontierCircuit (interpret)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {p q n d : ℕ} (L : Layout q p d n) (w : Steps q) (x : Bits d)

theorem measured :
    Circuit.measure (interpret (L.circuit w)) (load p L.src x) =
      (Circuit.measure (interpret w) (load q L.input x)).map (L.post ∘ scatter L.wires) := by
  have a : Acts L.bring L.pre := action p L.src (L.k+L.input) d L.inLow L.inHigh
  have b : Acts L.send L.post := action p L.dst (L.k+L.output) n L.outLow L.outHigh
  have j : Function.Bijective L.post :=
    (involutive p L.dst (L.k+L.output) n L.outLow L.outHigh).bijective
  rw [circuit,after _ _ _ b j,before _ _ _ a,pre_eq,rename_law,PMF.map_comp]

theorem exact_output :
    (Circuit.measure (interpret (L.circuit w)) (load p L.src x)).map (field L.dst L.dstHigh) =
      (Circuit.measure (interpret w) (load q L.input x)).map (field L.output L.outputFit) := by
  rw [measured,PMF.map_comp,read_eq]

end
end OwfCommit.CanonicalCircuit.Layout
