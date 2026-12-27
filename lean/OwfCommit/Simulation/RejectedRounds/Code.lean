import OwfCommit.Simulation.RoundInput.Input
import OwfCommit.Simulation.RejectedRounds.Physical
import OwfCommit.Simulation.PhaseCompiler.Endpoint

/-! One uniform gate emitter for the supported computation and all unsupported dimensions. The second branch creates only a fair flag. -/
namespace OwfCommit.RejectedRoundCode

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open PermutationIndexDivide (value value_append value_empty value_snoc)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat)
open GuessCircuitCost (Round)
open AdaptiveVerifierProgram (Program)
open RejectedRoundSession (Supported)
open VerifierScopeWitness (physical preserves)
open RoundInputCodeInput (roomFor qubits gate)
open GateStream (unary)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem fallback : RoundInputCodeInput.Run (fun J => RewindCompilerAssemble.source (physical J.d)) := by
  have P := GateArithmeticPacket.addr roomFor qubits
  have I := GateArithmeticPacket.addr roomFor (plus roomFor qubits (number roomFor 2))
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
  output : (x : Ready A) → PhysicalWorkspace.Program x.val.d
  raw : Computes (fun x : Ready A => x.val.size) (fun x => RoundInput.input x.val)
    (fun x => RewindCompilerAssemble.source (output x))
  valid : ∀ x, (output x).Preserves

variable {A : Program} (C : Core A)

def program (J : Round) : PhysicalWorkspace.Program J.d :=
  if h : Supported A J then C.output ⟨J,h⟩ else physical J.d

theorem valid (J : Round) : (program C J).Preserves := by
  unfold program
  split
  · exact C.valid _
  · exact preserves _

theorem raw : RoundInputCodeInput.Run (fun J => RewindCompilerAssemble.source (program C J)) := by
  apply branch roomFor (gate A)
  · apply C.raw.output
    intro x
    dsimp only
    rw [program,dite_eq_left x.property]
  · apply (fallback.restrict (fun x : {J // ¬ Supported A J} => x.val)).output
    intro x
    dsimp only
    rw [program,dite_eq_right x.property]

theorem emit : ∃ M : Machine, ∀ J, Outputs M J.size (RoundInput.input J)
    (RewindCompilerAssemble.source (program C J)) :=
  machine (raw C) (fits_of_computes (raw C) roomFor)

end

end OwfCommit.RejectedRoundCode
