import OwfCommit.Circuits.Printing.Round
import OwfCommit.Circuits.PrivateRegisters.Select
import OwfCommit.Arguments.Implementation.Count
import OwfCommit.Simulation.QueryCompiler.Binary

/-!
# Public input to a whole graph simulation

Use unary security parameter and vertex count, a framed binary private
dimension and the adjacency table. A single ordinary word determines
the entire list of simulator queries. The reference dimension, auxiliary
register, witness and private inputs are absent from this word.
-/
namespace OwfCommit.PrintedCircuit

open GuessCircuitCost HamiltonianProtocol SequentialSoundness
open CircuitSimulator (publicInput)
open CircuitSimulatorTrace (wires)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmGrowth (self Poly)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pair bounded mk head tail)
open WordAlgorithmSlice (joinBound joinWords)
open NPRowCodec (encodeNat)
open RoundInput (adjacency)
open VerifierQueryBinary (numberField)
open GateArithmeticPacket (cat)
open WordAlgorithmScan (project)
open GateArithmeticTable (room lift source extended index)
open WordAlgorithmTable (Given)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
set_option maxRecDepth 2800

structure Instance where
  n : ℕ
  h : ℕ
  graph : Graph h
  d : ℕ

namespace Instance

def size (x : Instance) := SimulatorCost.size x.n x.h x.d
def rounds (x : Instance) := logSquaredRounds x.n
def stage (x : Instance) (i : Fin x.rounds) : Round := ⟨x.n,x.h,x.graph,x.d,i⟩
def data (x : Instance) := adjacency x.graph
def dim (x : Instance) := encodeNat x.d
def fields (x : Instance) := joinWords x.dim x.data
def input := pair n (pair h fields)
abbrev bytes (x : Instance) := (input x).length
abbrev ComputesOn := Computes bytes input

theorem input_size : Fits size input := by
  have N : Poly size n := (self size).mono fun x => by unfold size SimulatorCost.size; omega
  have H : Poly size h := (self size).mono fun x => by unfold size SimulatorCost.size; omega
  have G : Fits size data := (H.mul H).mono fun x => by simp [data,adjacency]
  have Q : Poly size (fun x => Nat.clog 2 x.d) := (self size).mono fun x => by
    unfold size SimulatorCost.size; omega
  have D : Fits size dim := PrivateDimension.dimension_fits.compose (a := d) Q
  exact bounded N (bounded H (joinBound D G))

theorem room_input : Fits bytes input := self _

theorem parameters : ComputesOn (digits n) ∧ ComputesOn (digits h) ∧
    ComputesOn dim ∧ ComputesOn data := by
  have F := room_input
  have rest : ComputesOn (pair h fields) := tail (a := n) F
  have fit := fits_of_computes rest F
  have packed : ComputesOn fields := rest.seq (tail (a := h) fit)
  obtain ⟨D,G⟩ := WordAlgorithmSlice.split (u := dim) (v := data) (fits_of_computes packed F)
  exact ⟨head (a := n) F,rest.seq (head (a := h) fit),packed.seq D,packed.seq G⟩

theorem width : ComputesOn (digits fun x => wires x.d) := by
  have b : ComputesOn (fun x => GraphWire.frame (RoundInputCodeBinary.repr x.d)) :=
    parameters.2.2.1.output fun x => RoundInputCodeBinary.encoded _
  exact RoundInputCodeDimension.precision room_input ((project (w := fun _ => [])
    room_input (b.output fun x => (List.append_nil _).symm)).1)

theorem scale : ComputesOn (digits size) :=
  plus room_input (plus room_input (plus room_input parameters.1 parameters.2.1)
    width) (number room_input 1)

theorem count : ComputesOn (digits rounds) :=
  ArgumentImplementationCount.rounds room_input parameters.1

theorem inputs : Given bytes input rounds (fun x i => publicInput (stage x i)) := by
  have F := room_input
  have X := room F count
  have R := tail (a := fun i : WordAlgorithmLoop.Range rounds => i.2.val)
    (v := fun i => input i.1) X
  have N := numberField X (lift F count parameters.1)
  have H := numberField X (lift F count parameters.2.1)
  have D := R.seq (parameters.2.2.1.restrict (fun i : WordAlgorithmLoop.Range rounds => i.1))
  have I := numberField X (index F count)
  have G := R.seq (parameters.2.2.2.restrict (fun i : WordAlgorithmLoop.Range rounds => i.1))
  exact WordAlgorithmPair.mk X (lift F count scale) (cat X N (cat X H (cat X D (cat X I G))))

end Instance
end OwfCommit.PrintedCircuit
