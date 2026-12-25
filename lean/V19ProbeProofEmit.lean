import V19ProbeProofPhase
import V19ReadProofReverse

/-! The stage and its exact adjoint are serialized by the same clocked
stack routines. The generator receives only the public packet length. -/
namespace OwfCommit.V19ProbeProofEmit
open V19StackProofCode V19StackProofUnary V19StackProofCompose V19UniformWordMachine
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSub
open V19RoutineProofRelease (literal)
open V19RoutineProofList (concatenate)
open V19DecodeProofList (Commands)
open V19DecodeProofBlock (Fields typed)
open V19GateStream (rawStep encode decode_encode Block)
open V19ProbeProofPhase
open V19FiniteFlagPhase (computePhase)
open V19CircuitProofEmit (framed clock release)
open V19ReadProofReverse (inverse inverse_map)
open V19SelectProofCommands (one cons)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (M : Machine) {X : Type} {r m : X → ℕ} {u : X → Word}

def initial (n : ℕ) : Block := ⟨q M n,evaluator M n,[],[]⟩
def block (n : ℕ) : Block := ⟨q M n,circuit M n,[],[]⟩

theorem fields (input : Fits r u) (N : Computes r u (digits m)) :
    Fields r u (fun x => initial M (m x)) := by
  have A : Computes r u (fun x => encode (initial M (m x))) :=
    framed input M.program N (clock input N M) (number input 1)
  exact typed input A (fun _ => decode_encode _)

theorem half (input : Fits r u) (N : Computes r u (digits m)) :
    Commands r u (fun x => (stage M (m x)).map rawStep) := by
  have F := fields M input N
  have Q : Computes r u (digits fun x => q M (m x)) := F.qubits
  have A : Computes r u (digits fun x => (answer M (m x)).val) := by
    apply V19RoutineProofSum.numEq (minus input Q (number input 2))
    intro x
    rw [answer_val]
    unfold q V19CircuitProofXor.qubits V19ReversibleTransducerSchedule.size
    omega
  have U : Commands r u (fun x => (evaluator M (m x)).map rawStep) := F.forward
  have T := V19SelectProofCommands.t input (literal input [false]) A
  simp only [stage,computePhase,SimulatorCost.backward,List.map_append,inverse_map]
  exact concatenate input (concatenate input U (cons input T (one input T))) (inverse input U)

theorem full (input : Fits r u) (N : Computes r u (digits m)) :
    Fields r u (fun x => block M (m x)) := by
  have F := fields M input N
  refine ⟨F.qubits,?_,F.matchPhase,F.zeroPhase⟩
  change Commands r u (fun x => (circuit M (m x)).map rawStep)
  simp only [circuit,List.map_append]
  exact concatenate input (half M input N) (half M input N)

theorem bytes (input : Fits r u) (N : Computes r u (digits m)) :
    Computes r u (fun x => encode (block M (m x))) := (full M input N).bytes input

def Generates (G : Machine) : Prop := ∀ n, Outputs G n (ones n) (encode (block M n))

theorem uniform : ∃ G, Generates M G := by
  have h : Fits id (digits id) := fit.mpr (self _)
  exact release h (bytes M h (V19RoutineProofCalc.identity _ _))

end
end OwfCommit.V19ProbeProofEmit
