import OwfCommit.Strings.Compile

/-! A concrete test of the uniform sender and the compiler. The two-round
fixture checks the opening word against the proposed bit. It is used only
to exercise the interfaces, with no security assumption. -/
namespace OwfCommit.StringCommitment.Example

open FiniteGateSet (basis stepOf)
open GateStream (rawStep encodeStep)
open TerminalCircuitArm (Coord desc)
open ArgumentImplementationCode (Block)
open ArgumentImplementationJobs (unary_room)
open WordAlgorithmJoin (number)
open WordAlgorithmRelease (literal)
open WordAlgorithmSequence (serial)
open SharedOpeningProgram (Hardware)
open VerifierInputWalk (Steps)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2300

def protocol : BitProtocol where
  rounds _ := 2
  senderCoins _ := 0
  receiverCoins _ := 1
  send _ b _ _ := [b]
  reply _ r _ _ := List.ofFn r
  openBit _ b _ _ := [b]
  verify _ _ b w := decide (w = [b])

theorem correct : PerfectlyCorrect protocol := by
  intro n b s r
  exact decide_eq_true (Eq.refl [b])

theorem public_protocol : Public protocol := by
  refine ⟨number (unary_room id) 2,number (unary_room id) 1,fun _ => Nat.zero_lt_succ 1,
    ⟨1,0,?_⟩,?_,?_⟩
  · intro n r t a
    simp [protocol]
  · intro X r n u v h s F N T V S
    exact S
  · intro X r n u v h b F N T B V
    exact WordAlgorithmEqual.words F V B

private def sendBlock : Block 1 := ⟨1,[stepOf (.h 1)]⟩
private def preparation : Steps 1 := [stepOf (.h 0)]
private def readout : Steps 1 := [stepOf (.x 0)]

private theorem single (i : Coord 1) : desc i = [(basis 1).symm i 0] := by
  simp [desc,List.ofFn_succ]

/-- A Hadamard on the fresh environment yields the message and the next
control. The private register supplies the opening bit and its witness. -/
def sender (m : ℕ → ℕ) : Sender m where
  width _ := 1
  cap _ := 1
  send _ _ _ := sendBlock
  report _ _ _ i := (desc i,desc i)
  prepare _ _ _ := preparation
  read _ _ _ := readout
  opening _ _ _ i _ := ((basis 1).symm i 0,desc i)
  accept _ _ _ i := (basis 1).symm i 0

theorem uniform (m : ℕ → ℕ) : Uniform (sender m) := by
  have one := number (unary_room id) 1
  refine ⟨one,one,fun _ _ _ => le_rfl,fun _ _ _ => le_rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n h c i
    exact ⟨(TerminalCircuitArm.desc_length i).le,(TerminalCircuitArm.desc_length i).le⟩
  · intro X r n u c h Q
    exact literal Q.fit sendBlock.encode
  · intro X r n u c h i Q Z
    exact ⟨Z,Z⟩
  · intro X r n u c h Q
    exact literal Q.fit (serial encodeStep (preparation.map rawStep))
  · intro X r n u c h Q
    exact literal Q.fit (serial encodeStep (readout.map rawStep))
  · intro X r n u c h i j Q Z J
    exact ⟨Z.output fun x => single (i x),Z⟩
  · intro X r n u c h i Q Z
    exact Z.output fun x => single (i x)

theorem valid_opening (m : ℕ → ℕ) (n : ℕ) (x : Row) (i : Coord 1) :
    valid protocol (sender m) n x i = true := by
  apply decide_eq_true
  intro j
  exact decide_eq_true (single i)

/-- One hardware pair implements the example at length n for every n. -/
theorem compiled :
    ∃ B : Hardware, ∃ k : ℕ → ℕ, Generated k ∧ ∀ n,
      ∃ seed : Block (1 + k n), Implements protocol (sender id) n B (k n) seed :=
  compile_sampled_sender public_protocol (uniform id) TerminalCircuitOutput.clock

theorem empty (i : ℕ) :
    simulatePrefixAndSend protocol (sender id) 0 i = ProverInitializationScript.Script.pure none := by
  simp [simulatePrefixAndSend]

private theorem traffic (n l : ℕ) :
    Traffic protocol (sender id) n (List.replicate l ([false],[false])) := by
  intro z hz
  obtain rfl := List.eq_of_mem_replicate hz
  exact ⟨le_rfl,fun _ => false,[],by simp [protocol,List.ofFn_succ]⟩

/-- At each positive length every index admits both the intermediate
request and the terminal request, including the very last index. -/
theorem positive (n : ℕ) (i : Fin (n+1)) :
    (∃ y : Middle protocol (sender id), y.n = n+1 ∧ y.q.i.val = i.val) ∧
    (∃ y : End protocol (sender id), y.n = n+1 ∧ y.q.i.val = i.val) := by
  let q := fun j : ℕ =>
    (⟨i,(List.replicate (i.val * 2) ([false],[false]),[false]),
      List.replicate j ([false],[false]),List.length_replicate,List.length_replicate,
      ⟨traffic _ _,le_rfl⟩,traffic _ _⟩ : Cut protocol (sender id) (n+1) j)
  exact ⟨⟨⟨n+1,1,Nat.zero_lt_one,Nat.lt_succ_self 1,q 1⟩,rfl,rfl⟩,⟨⟨n+1,q 2⟩,rfl,rfl⟩⟩

end
end OwfCommit.StringCommitment.Example
