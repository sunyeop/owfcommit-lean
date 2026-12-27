import OwfCommit.Arguments.Implementation.Fields
import OwfCommit.Simulation.PhaseCompiler.Walk

/-! Emit a borrowed toggle for any computable first control and contiguous tail. Run the certified phase traversal with these addresses as its initial work list. -/
namespace OwfCommit.ArgumentImplementationBorrow

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open GateArithmeticTable (room lift)
open WordAlgorithmSequence (serial Data)
open FiniteGateSet
open GateStream (rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open FiniteFlagPhase SZKPhaseToggle
open RewindCompilerTree (Node gates_eq)
open RewindCompilerFrame (base)
open RewindCompilerBank (bank Cell)
open RewindCompilerBits (traceBits)
open RewindCompilerWalk (weight perNode walk_run)
open StackProgramLower (init)
open VerifierInputField (unary)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

def ticks (q : ℕ) := 2*(q+1)^3 * perNode q + 1

theorem walk_machine : ∃ P : UniformWordMachine.Program, ∀ (q : ℕ) (N : Node),
    N.Fits q → N.gates.length ≤ (q+1)^3 →
      WordAlgorithmTotal.output (P.run (ticks q+1) (RewindCompilerFrame.frame N)) =
        traceBits false N.gates := by
  obtain ⟨P,hP⟩ := StackProgramLower.compile (RewindCompilerBody.walk false) .jobs
  refine ⟨P,?_⟩
  intro q N fits len
  have ready : init Cell.jobs (RewindCompilerFrame.frame N) =
      bank (base 0 0) [] (RewindCompilerFrame.frame N) := by
    funext i
    cases i with
    | reg r => cases r <;> rfl
    | _ => rfl
  have bound : weight N * perNode q + 1 ≤ ticks q := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    unfold weight
    omega
  have run := (walk_run N fits (Nat.zero_le _) (Nat.zero_le _) false []).weaken bound
  rw [← ready] at run
  obtain ⟨out,h,val⟩ := hP run
  rw [h]
  exact val

variable {X : Type} {r q : X → ℕ} {u : X → Word}

theorem cost (input : Fits r u) (Q : Computes r u (digits q)) :
    Computes r u (digits fun x => ticks (q x)+1) :=
  plus input (plus input (times input (times input (number input 2)
    (power input (plus input Q (number input 1)) 3))
    (plus input (times input (number input 256) Q) (number input 110)))
    (number input 1)) (number input 1)

structure Arguments (r : X → ℕ) (u : X → Word) (N : X → Node) : Prop where
  head : Computes r u (digits fun x => (N x).head)
  start : Computes r u (digits fun x => (N x).start)
  count : Computes r u (digits fun x => (N x).count)
  target : Computes r u (digits fun x => (N x).target)
  spare : Computes r u (digits fun x => (N x).spare)

theorem trace {N : X → Node} (input : Fits r u) (Q : Computes r u (digits q))
    (A : Arguments r u N) (fit : ∀ x, (N x).Fits (q x))
    (len : ∀ x, (N x).gates.length ≤ (q x+1)^3) :
    Computes r u (fun x => traceBits false (N x).gates) := by
  have v : Computes r u (fun x => RewindCompilerFrame.frame (N x)) :=
    cat input (literal input [true]) (cat input (cat input (cat input
      (cat input (unary input A.head) (unary input A.start)) (unary input A.count))
      (unary input A.target)) (unary input A.spare))
  obtain ⟨P,hP⟩ := walk_machine
  exact (WordAlgorithmTotal.simulate input P v (cost input Q)).2.1.output fun x =>
    hP _ _ (fit x) (len x)

theorem recover {w : ∀ x, List (Step gates (2^q x))} (input : Fits r u) (Q : Computes r u (digits q))
    (U : Computes r u (fun x => encodeWord ((w x).map rawStep))) :
    Commands r u (fun x => (w x).map rawStep) := by
  apply (VerifierInputList.scan input U Q).1.output
  intro x
  have eq := VerifierInputWalk.read_ok (w x) []
  rw [List.append_nil] at eq
  dsimp only
  rw [eq]

theorem generate (cs : ∀ x, List (Fin (q x))) (b s : ∀ x, Fin (q x))
    (nd : ∀ x, (b x :: s x :: cs x).Nodup) {N : X → Node}
    (input : Fits r u) (Q : Computes r u (digits q)) (A : Arguments r u N)
    (fit : ∀ x, (N x).Fits (q x)) (controls : ∀ x, (cs x).map Fin.val = (N x).controls)
    (target : ∀ x, (b x).val = (N x).target) (spare : ∀ x, (s x).val = (N x).spare) :
    Commands r u (fun x => (reversibleWord (borrowed (cs x) (b x) (s x) (nd x))).map rawStep) := by
  have eq (x : X) := gates_eq (N x) _ _ _ (nd x) (controls x) (target x) (spare x)
  have len (x : X) : (N x).gates.length ≤ (q x+1)^3 := by
    rw [← eq x,List.length_map]
    apply (borrowed_length_le _ _ _ (nd x)).trans
    have h := (nd x).length_le_card
    simp only [List.length_cons,Fintype.card_fin] at h
    apply Nat.pow_le_pow_left
    omega
  apply recover input Q
  apply (cat input (trace input Q A fit len) (literal input [false])).output
  intro x
  rw [← eq x,RewindCompilerBits.encode_flat]
  simp only [traceBits,RewindCompilerBits.oriented,Bool.false_eq_true,ite_false,
    reversibleWord,List.flatMap_map,List.map_map]
  rfl

end OwfCommit.ArgumentImplementationBorrow
