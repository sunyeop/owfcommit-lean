import OwfCommit.Circuits.Arithmetic.NativeInput
import OwfCommit.Circuits.Arithmetic.Emit
import OwfCommit.Machines.WordAlgorithms.Width

/-! A single finite emitter for the native evaluation circuit in the physical order used by the commitment proof. -/
namespace OwfCommit.GateArithmeticNative

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FiniteGateSet RewindCompilerBits
open GateStream (unary)
open GateArithmeticPacket
open UniformWordMachine GateArithmeticLogic
open ReversibleTransducerStep (Label Stack Bank Wire width coord pc cell outputBank clockBank)
open ReversibleTransducerLogic (Test)
open GateArithmeticCoord GateArithmeticTable
open GateArithmeticLayout
open GateArithmeticSchedule
open ReversibleTransducerSchedule (Network)
open ReversibleTransducerStep (clauses)
open ReversibleOWFReadout (readout)
open FairTapeMachine (WidthCode)
open UniformInverter (ClassicalCode)
open ReversibleOWF (capacity qubits compileAtWidth opcodeStreamWithWidth)
open SimulatorCost
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n k : X → ℕ} {u : X → Word} {d : ℕ → ℕ}

theorem generate (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (M : Machine) :
    Computes r u (fun x => GateStream.encode
      ⟨qubits M (n x) (k x),compileAtWidth M (n x) (k x),[],[]⟩) := by
  have t := GateArithmeticEmit.clock input N M
  have cap := plus input (plus input (times input (number input 2) N) (number input 1)) t
  apply GateArithmeticEmit.uniform input M.program N cap K t
    (fun x => ReversibleOWFInput.init M.program (n x) (capacity M (n x)))
  · exact fun x j v h => (ReversibleOWFInput.init_arity M.program (n x)
      (capacity M (n x)) j v h).trans (by decide)
  · exact GateArithmeticNativeInput.initial input M.program N cap N _

theorem encoded (input : Fits r u) (N : Computes r u (digits n)) (C : ClassicalCode d)
    (W : WidthCode d) :
    Computes r u (fun x => opcodeStreamWithWidth C W (n x)) := by
  apply (generate input N (WordAlgorithmWidth.invoke W input N) C.machine).output
  intro x
  rw [opcodeStreamWithWidth,ReversibleOWF.blockWithWidth_eq]
  rfl

theorem uniform (C : ClassicalCode d) (W : WidthCode d) :
    ∃ G : Machine, ∀ n, Outputs G n (ones n) (opcodeStreamWithWidth C W n) := by
  have h : Fits id (digits id) := fit.mpr (self _)
  exact GateArithmeticEmit.release h (encoded h (identity _ _) C W)

open TwoPhaseCommitment

/-- The emitted native evaluator acts as the function in the one-wayness premise
and restores all work wires even in the presence of a reference system. -/
theorem of_owf {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (W : WidthCode d) :
    ∃ (C : ClassicalCode d) (G : Machine),
      (∀ n, ∃ out, G.run n (ones n) = some out ∧ GateStream.decode out.output =
        some ⟨qubits C.machine n (d n),ReversibleOWF.compile C n,[],[]⟩) ∧
      ∀ n ref (x : Bits n) (z : Bits (d n)) (a : Bits (qubits C.machine n (d n)))
        (v w : Fin (2^ref)),
        let q := qubits C.machine n (d n)
        run (CHVStartupWirePadding.padWord ref (ReversibleOWF.compile C n))
          (CHVStartupWirePadding.pairBasis q ref (basis q a,v))
          (CHVStartupWirePadding.pairBasis q ref (basis q
            (ReversibleOWF.registers C.machine n (d n) x z),w)) =
        if v = w then if a = ReversibleOWF.registers C.machine n (d n) x
          (fun j => xor (z j) (f n x j)) then 1 else 0 else 0 := by
  obtain ⟨C,agree⟩ := hf.computable
  change ClassicalCode d at C
  change C.eval = f at agree
  obtain ⟨G,h⟩ := uniform C W
  refine ⟨C,G,?_,?_⟩
  · intro n
    obtain ⟨out,e,v⟩ := h n
    exact ⟨out,e,by rw [v,ReversibleOWF.opcodeStreamWithWidth_decodes]⟩
  · intro n ref x z a v w
    simpa only [agree] using ReversibleOWF.run_reference_entry C n ref x z a v w

end OwfCommit.GateArithmeticNative
