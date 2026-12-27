import OwfCommit.Circuits.Participants.VerifierClock
import OwfCommit.Circuits.GateLists.AlphabetReply

/-!
# Compiling the restricted classical ports

The proof treats every phase, including delivery and abort, every
message content, and every outcome of the fresh measured register.
-/
namespace OwfCommit.CircuitModel

open ClassicalInteraction
open AdaptiveVerifierQuery (Query)
open SharedOpeningProgram (Hardware)
open StackProgramCompose (Outputs)
open CircuitAlphabet (Agree)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

private theorem cast_env {a b : ℕ} (e : a = b) (W : Port a) :
    (e ▸ W : Port b).env = W.env := by cases e; rfl

theorem call_env {Q d : ℕ} {v : Option Message} {W : Port d}
    (loaded : call Q d v = some W) : W.env ≤ Q := by
  unfold call at loaded
  obtain ⟨w,_,h⟩ := Option.bind_eq_some_iff.mp loaded
  obtain ⟨b,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i room
  rw [← Option.some.inj h,cast_env]
  simp only [install]
  unfold GateStream.Block.size at room
  omega

namespace NandVerifier
variable (A : NandVerifier)

theorem constraints (q : Query) (W : Port q.round.d)
    (valid : A.denote.load q.round.size q.round.d q.encode = some W) :
    q.encode.length ≤ A.limit q.round.size ∧ W.env ≤ A.logic.gates.limit q.round.size := by
  simp only [denote] at valid
  split at valid
  · contradiction
  · exact ⟨Nat.le_of_not_lt ‹_›,call_env valid⟩

open private OwfCommit.CircuitModel.Network.emitted_bound from OwfCommit.Circuits.Uniform.Network

theorem load_eq (M : Hardware)
    (H : Metered size Query.encode (fun q => A.gatePacket q.round.size q.encode) A.limit M.gates)
    (q : Query) : A.denote.load q.round.size q.round.d q.encode =
      (machine M).load q.round.size q.round.d q.encode := by
  rw [← call_machine M q.round.size q.round.d q.encode _
    (OwfCommit.CircuitModel.Network.emitted_bound M q.round.size q.encode)]
  by_cases big : A.limit q.round.size < q.encode.length
  · simp only [denote,big,ite_true,emitted]
    cases e : M.gates.run q.round.size q.encode with
    | none => rfl
    | some a =>
      have empty : a.output = [] := (H.correct q a e).trans (ite_eq_left big)
      rw [Option.map_some,empty]
      rfl
  · obtain ⟨em,len⟩ := Network.gates_output (M := M) (H.fits q (Nat.le_of_not_lt big))
    simp only [size,gatePacket,big,ite_false] at em len
    simp only [denote,big,ite_false,em]
    exact Network.call_packet _ _ _ [true] rfl _ len

theorem compile : ∃ M : Hardware, Agree A.denote (machine M) := by
  obtain ⟨G,hg⟩ := A.gates
  obtain ⟨R,hr⟩ := A.reader
  let M : Hardware := ⟨G,R⟩
  refine ⟨M,A.load_eq M hg,?_⟩
  intro q W loaded
  obtain ⟨req,env⟩ := A.constraints q W loaded
  have same (u : Message) (le : u.length ≤ W.env) :
      A.denote.read q.round.size (q.encode ++ u) =
        (machine M).read q.round.size (q.encode ++ u) :=
    (Network.read_output (M := M) (hr q u req (le.trans env))).symm
  unfold Interface.measure Interface.actOn
  congr 1
  funext i
  simp only [Interface.result,ite_true,Interface.retime]
  rw [same _ (by simp)]

def toHardware : Hardware := A.compile.choose

theorem correct : Agree A.denote (machine A.toHardware) := A.compile.choose_spec

end NandVerifier
end
end OwfCommit.CircuitModel
