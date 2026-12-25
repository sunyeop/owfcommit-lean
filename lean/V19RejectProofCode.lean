import V19RoundProofInput
import V19RejectProofPhysical
import V19PhaseProofEndpoint

/-! One uniform gate emitter for the supported computation and all unsupported dimensions. The second branch creates only a fair flag. -/
namespace OwfCommit.V19RejectProofCode

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RankProofDivide (value value_append value_empty value_snoc)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat)
open GuessCircuitCost (Round)
open V19AdaptiveVerifierProgram (Program)
open V19RejectProofSession (Supported)
open V19VerifierScopeWitness (physical preserves)
open V19RoundProofInput (roomFor qubits gate)
open V19GateStream (unary)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem fallback : V19RoundProofInput.Run (fun J => V19PhaseProofAssemble.source (physical J.d)) := by
  have P := V19CircuitProofPacket.addr roomFor qubits
  have I := V19CircuitProofPacket.addr roomFor (plus roomFor qubits (number roomFor 2))
  have head := cat roomFor P (literal roomFor (unary 1))
  have body := cat roomFor (literal roomFor [true,false,false,false,false]) I
  apply (cat roomFor head (cat roomFor body (literal roomFor [false]))).output
  intro J
  let p := Nat.clog 2 J.d
  change unary p ++ unary 1 ++ (([true,false,false,false,false] ++ unary (p+2)) ++ [false]) =
    unary p ++ unary 1 ++ (true :: (([false,false,false,false] ++ (unary (p+2) ++ [])) ++ [false]))
  simp [List.append_assoc]

abbrev Ready (A : Program) := {J : Round // Supported A J}

structure Core (A : Program) where
  output : (x : Ready A) → V19PhysicalWorkspace.Program x.val.d
  raw : Computes (fun x : Ready A => x.val.size) (fun x => V19RoundInput.input x.val)
    (fun x => V19PhaseProofAssemble.source (output x))
  valid : ∀ x, (output x).Preserves

variable {A : Program} (C : Core A)

def program (J : Round) : V19PhysicalWorkspace.Program J.d :=
  if h : Supported A J then C.output ⟨J,h⟩ else physical J.d

theorem valid (J : Round) : (program C J).Preserves := by
  unfold program
  split
  · exact C.valid _
  · exact preserves _

theorem raw : V19RoundProofInput.Run (fun J => V19PhaseProofAssemble.source (program C J)) := by
  apply branch roomFor (gate A)
  · apply C.raw.output
    intro x
    dsimp only
    rw [program,dite_eq_left x.property]
  · apply (fallback.restrict (fun x : {J // ¬ Supported A J} => x.val)).output
    intro x
    dsimp only
    rw [program,dite_eq_right x.property]

theorem emit : ∃ M : Machine, ∀ J, Outputs M J.size (V19RoundInput.input J)
    (V19PhaseProofAssemble.source (program C J)) :=
  machine (raw C) (fits_of_computes (raw C) roomFor)

end

end OwfCommit.V19RejectProofCode
