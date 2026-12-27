import OwfCommit.Circuits.Uniform.Network
import OwfCommit.Circuits.Uniform.ClockEvalPrefix
import OwfCommit.Circuits.Participants.Prefix
import OwfCommit.Simulation.VerifierInput.Block

/-!
# Enforcing the physical array limit in a classical circuit evaluator

A NAND circuit can emit more bytes than its own input width. Replacing
an oversized *block* by a failed packet is sound. Testing the byte count
instead would discard valid gates. The preparation packet has a separate
unary memory field that is skipped only for this size test.
-/
namespace OwfCommit.CircuitModel.Network

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPair (pack pair)
open WordAlgorithmRelease (erase literal)
open WordAlgorithmPredicate (natLt iteWord)
open WordAlgorithmSlice (take)
open VerifierInputBlock (candidate fields recover)
open VerifierInputField (after suffix after_pack)
open GateStream (Block decode)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2200

def checkSize (Q : ℕ) (payload bytes : Message) : Message :=
  if Q < (candidate payload).size then [] else bytes

def packet (Q : ℕ) (w v : Message) : Message :=
  checkSize Q (if w.take 1 = [true] then v else after v) v

private theorem candidate_eq {v : Message} {b : Block} (h : decode v = some b) : candidate v = b := by
  rw [CanonicalGateStream.encode_of_decode h,recover]

private theorem unary {v t : Message} {p : ℕ} (h : GraphWire.readUnary v = some (p,t)) :
    v = pack p t := by
  rcases WordAlgorithmFrame.decompose v with e | ⟨w,e⟩
  · rw [e,WordAlgorithmFrame.read_all] at h
    contradiction
  · have a : GraphWire.readUnary v = some (WordAlgorithmFrame.leading v,w) :=
      (congrArg GraphWire.readUnary e).trans (GraphWire.readUnary_prefix ..)
    obtain ⟨hp,ht⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans a))
    rw [hp,ht]
    exact e

private theorem subset (Q : ℕ) (u v : Message) :
    checkSize Q u v = [] ∨ checkSize Q u v = v := by
  unfold checkSize
  split <;> simp

/-- The old execution accepts every decoded block whose bytes fit its
clock. Compilation has to reject oversized blocks before changing clocks. -/
theorem call_packet (Q d Q' : ℕ) (w : Message) (flag : w.take 1 = [true]) (a : Option Message)
    (enough : (packet Q w (a.getD [])).length ≤ Q') :
    call Q d a = call Q' d (some (packet Q w (a.getD []))) := by
  cases a with
  | none => simp [packet,checkSize,call]; rfl
  | some v =>
    simp only [packet,flag,ite_true,Option.getD_some] at enough ⊢
    cases e : decode v with
    | none =>
      rcases subset Q v v with k|k <;> rw [k] <;> simp [call,e]
      rfl
    | some b =>
      rw [checkSize,candidate_eq e] at enough ⊢
      by_cases big : Q < b.size
      · have fail : ¬ b.size ≤ Q := by omega
        simp [call,e,big,fail]
        rfl
      · rw [ite_eq_right big] at enough ⊢
        have fit := (GateStream.decode_size e).trans enough
        simp [call,e,show b.size ≤ Q by omega,fit,install_eq]

theorem boot_packet (Q Q' : ℕ) (w : Message) (flag : w.take 1 ≠ [true]) (a : Option Message)
    (enough : (packet Q w (a.getD [])).length ≤ Q') :
    boot Q a = boot Q' (some (packet Q w (a.getD []))) := by
  cases a with
  | none => simp [packet,checkSize,boot]; rfl
  | some v =>
    simp only [packet,flag,ite_false,Option.getD_some] at enough ⊢
    cases e : GraphWire.readUnary v with
    | none =>
      rcases subset Q (after v) v with k|k <;> rw [k] <;> simp [boot,e]
      rfl
    | some z =>
      obtain ⟨p,t⟩ := z
      have tail : after v = t := by rw [unary e,after_pack]
      rw [tail] at enough ⊢
      cases h : decode t with
      | none =>
        rcases subset Q t v with k|k <;> rw [k] <;> simp [boot,e,h]
        rfl
      | some b =>
        rw [checkSize,candidate_eq h] at enough ⊢
        by_cases big : Q < b.size
        · have fail : ¬ b.size ≤ Q := by omega
          simp [boot,e,h,big,fail]
          rfl
        · rw [ite_eq_right big] at enough ⊢
          have len : t.length ≤ v.length := by rw [unary e,WordAlgorithmPair.pack_len]; omega
          have fit := (GateStream.decode_size h).trans (len.trans enough)
          simp [boot,e,h,show b.size ≤ Q by omega,fit,install_eq]

variable {X : Type} {r n : X → ℕ} {u w v : X → Message}

theorem size_computes (F : Fits r u) (V : Computes r u v) :
    Computes r u (digits fun x => (candidate (v x)).size) := by
  have B := fields F V
  have f := WordAlgorithmSequence.count F B.forward
  have m := WordAlgorithmSequence.count F B.matchPhase
  have z := WordAlgorithmSequence.count F B.zeroPhase
  apply WordAlgorithmSum.numEq (plus F (plus F (plus F B.qubits f) m) z)
  intro x
  simp [Block.raw,Block.size]

theorem packet_computes (F : Fits r u) (N : Computes r u (digits n))
    (W : Computes r u w) (V : Computes r u v) :
    Computes r u (fun x => packet (n x) (w x) (v x)) := by
  have first := WordAlgorithmEqual.words F (take F W (number F 1)) (literal F [true])
  have bytes := iteWord F first V (suffix F V)
  exact iteWord F (natLt F N (size_computes F bytes)) (erase F) V

end
end OwfCommit.CircuitModel.Network
