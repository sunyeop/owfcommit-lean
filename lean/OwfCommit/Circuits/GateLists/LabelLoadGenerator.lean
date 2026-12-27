import OwfCommit.Circuits.GateLists.LabelLoad

/-!
# Bounded classical input generates the X gates

One Mathlib TM0 computes both lists from the public packet. The number
of X gates, including removal of the header, is at most twice the
length of the bounded public field. No index bit is a classical input.
-/
namespace OwfCommit.CircuitLabel.Implementation

open FrontierCircuit (Device)
open FrontierCircuit.Control (encode)
open UniformTuringMachine (Polynomial machine_iff)
open CircuitInverter (sized_iff)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (self const)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmPair (pack)
open WordAlgorithmFlush (fits_of_computes)
open VerifierInputList (Commands)
open GateStream (rawStep)
open InstructionReaderReverse (inverse inverse_map)
open SimulatorCost (backward)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 790000
set_option maxRecDepth 2600

variable {A : Device} (L : Implementation A)

def loader (x : Public) : Message :=
  let w := L.loadWord x.n x.transcript x.control (memoryBits A x.n)
  pack (L.size x.n (memoryBits A x.n))
    (GraphWire.frame (encode (w.map rawStep)) ++ encode ((backward w).map rawStep))

theorem loader_generated : Polynomial Public.n (available A) L.loader := by
  have h : Fits Public.n (available A) :=
    ((self Public.n).add (((limits A).1.restrict Public.n).add
      (const Public.n 1))).mono (available_length A)
  have N : Computes Public.n (available A) (digits Public.n) :=
    (WordAlgorithmScan.prefixLen h (identity _ _)).output fun x => by
      simp only [digits,available,WordAlgorithmFrame.leading_pack]
  have W : Computes Public.n (available A) (fun x => publicWord A x.n x.transcript x.control) :=
    (prepare_computes A h (identity _ _)).output fun x => prepare_clipped A _ _ _
  have E := ((sized_iff _).mpr (extent_computes A)).invoke h N
  obtain ⟨Q,S,_⟩ := L.array.block.fields
  have B := Q.invoke h E
  have Z := plus h B (plus h E (S.invoke h E))
  have U : Commands Public.n (available A)
      (fun x => (L.loadWord x.n x.transcript x.control (memoryBits A x.n)).map rawStep) :=
    SimulatorCoinsInitCommands.headerCommands h Z B W
  have D : Computes Public.n (available A) L.loader := by
    unfold loader
    simp only [backward,inverse_map]
    exact WordAlgorithmPair.mk h Z
      (GateArithmeticPacket.cat h (WordAlgorithmScan.wrap h U) (inverse h U))
  exact (machine_iff h).mpr (WordAlgorithmRelease.machine D (fits_of_computes D h))

end
end OwfCommit.CircuitLabel.Implementation
