import V19CircuitProofNativeInput
import V19CircuitProofEmit
import V19RoutineProofWidth

/-! A single finite emitter for the native evaluation circuit in the physical order used by the commitment proof. -/
namespace OwfCommit.V19CircuitProofNative

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FiniteGateSet V19PhaseProofBits
open V19GateStream (unary)
open V19CircuitProofPacket
open V19UniformWordMachine V19CircuitProofLogic
open V19ReversibleTransducerStep (Label Stack Bank Wire width coord pc cell outputBank clockBank)
open V19ReversibleTransducerLogic (Test)
open V19CircuitProofCoord V19CircuitProofTable
open V19CircuitProofLayout
open V19CircuitProofSchedule
open V19ReversibleTransducerSchedule (Network)
open V19ReversibleTransducerStep (clauses)
open V19ReversibleOWFReadout (readout)
open V19FairTapeMachine (WidthCode)
open V19UniformInverter (ClassicalCode)
open V19ReversibleOWF (capacity qubits compileAtWidth opcodeStreamWithWidth)
open SimulatorCost
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n k : X → ℕ} {u : X → Word} {d : ℕ → ℕ}

theorem generate (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (M : Machine) :
    Computes r u (fun x => V19GateStream.encode
      ⟨qubits M (n x) (k x),compileAtWidth M (n x) (k x),[],[]⟩) := by
  have t := V19CircuitProofEmit.clock input N M
  have cap := plus input (plus input (times input (number input 2) N) (number input 1)) t
  apply V19CircuitProofEmit.uniform input M.program N cap K t
    (fun x => V19ReversibleOWFInput.init M.program (n x) (capacity M (n x)))
  · exact fun x j v h => (V19ReversibleOWFInput.init_arity M.program (n x)
      (capacity M (n x)) j v h).trans (by decide)
  · exact V19CircuitProofNativeInput.initial input M.program N cap N _

theorem encoded (input : Fits r u) (N : Computes r u (digits n)) (C : ClassicalCode d)
    (W : WidthCode d) :
    Computes r u (fun x => opcodeStreamWithWidth C W (n x)) := by
  apply (generate input N (V19RoutineProofWidth.invoke W input N) C.machine).output
  intro x
  rw [opcodeStreamWithWidth,V19ReversibleOWF.blockWithWidth_eq]
  rfl

theorem uniform (C : ClassicalCode d) (W : WidthCode d) :
    ∃ G : Machine, ∀ n, Outputs G n (ones n) (opcodeStreamWithWidth C W n) := by
  have h : Fits id (digits id) := fit.mpr (self _)
  exact V19CircuitProofEmit.release h (encoded h (identity _ _) C W)

open TwoPhaseCommitment

/-- The emitted native evaluator acts as the function in the one-wayness premise
and restores all work wires even in the presence of a reference system. -/
theorem of_owf {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (W : WidthCode d) :
    ∃ (C : ClassicalCode d) (G : Machine),
      (∀ n, ∃ out, G.run n (ones n) = some out ∧ V19GateStream.decode out.output =
        some ⟨qubits C.machine n (d n),V19ReversibleOWF.compile C n,[],[]⟩) ∧
      ∀ n ref (x : Bits n) (z : Bits (d n)) (a : Bits (qubits C.machine n (d n)))
        (v w : Fin (2^ref)),
        let q := qubits C.machine n (d n)
        run (V19CHVStartupWirePadding.padWord ref (V19ReversibleOWF.compile C n))
          (V19CHVStartupWirePadding.pairBasis q ref (basis q a,v))
          (V19CHVStartupWirePadding.pairBasis q ref (basis q
            (V19ReversibleOWF.registers C.machine n (d n) x z),w)) =
        if v = w then if a = V19ReversibleOWF.registers C.machine n (d n) x
          (fun j => xor (z j) (f n x j)) then 1 else 0 else 0 := by
  obtain ⟨C,agree⟩ := hf.computable
  change ClassicalCode d at C
  change C.eval = f at agree
  obtain ⟨G,h⟩ := uniform C W
  refine ⟨C,G,?_,?_⟩
  · intro n
    obtain ⟨out,e,v⟩ := h n
    exact ⟨out,e,by rw [v,V19ReversibleOWF.opcodeStreamWithWidth_decodes]⟩
  · intro n ref x z a v w
    simpa only [agree] using V19ReversibleOWF.run_reference_entry C n ref x z a v w

end OwfCommit.V19CircuitProofNative
