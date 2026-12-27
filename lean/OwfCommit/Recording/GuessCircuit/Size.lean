import OwfCommit.Recording.GuessCircuit.Frame
import OwfCommit.Trees.HonestReplyWidth

/-! The frame size grows by a polynomial amount per sender exchange, independently of the padded workspace. -/
namespace OwfCommit.GuessCircuitSize

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmBit WordAlgorithmSub
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open SenderMachine (Program width)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule
open ResponseSamplerOption (encode)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerCompose (fixed transform)
open WordAlgorithmScan (project wrap)
open WordAlgorithmTrace (record)
open SenderMachine (interpreter memory)
open GuessCircuitPrefix (Place step span)
open SenderCircuitPlan (send)
open private OwfCommit.ContinuationTrial.destination from OwfCommit.Binding.ContinuationTrial
open GateArithmeticPacket (cat)
open GuessCircuitFrame (place placeData format parse unpack report reportData sent)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (A : Program) (n k : ℕ)

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "fuel₀" => (SenderMachine.observer A).fuel n
local notation "maxReply" => HonestReplyWidth.bound I.wire d n

def increment (I : Index F) (d : ℕ → ℕ) (A : Program) (n : ℕ) :=
  16 + 5 * (SenderMachine.observer A).fuel n + 4 * HonestReplyWidth.bound I.wire d n

def sizeOfPlace (a : Place) : ℕ := (place a).length

def sizeOfRecord (t : Transcript) : ℕ := 2 * (record t).length + 2

theorem live (t : Transcript) (c : Message) :
    sizeOfPlace (some (t,c)) = sizeOfRecord t + c.length := by
  simp [sizeOfPlace,place,encode,placeData,GraphWire.frame_length,sizeOfRecord]
  omega

theorem empty : sizeOfPlace Option.none = 1 := rfl

variable (z : Bits ((PublicTheorem.protocol I.wire f).receiverCoins n))

theorem growth (t : Transcript) (m : Message) :
    sizeOfRecord (t ++ [(m,(P₀).reply n z t m)]) ≤
      sizeOfRecord t + (16 + 4 * m.length + 4 * maxReply) := by
  have B := HonestReplyWidth.reply_length I.wire f n z t m
  simp only [sizeOfRecord,record,WordAlgorithmPair.pack_len,List.length_append,
    List.length_cons,List.length_nil,WordAlgorithmTrace.body_append,WordAlgorithmTrace.body_cons,
    WordAlgorithmTrace.body_nil,GraphWire.frame_length]
  omega

theorem launch (t : Transcript) (m c : Message) :
    sizeOfPlace (GuessCircuitRoot.start S₀ R₀ n z t m c) ≤
      sizeOfRecord t + (16 + 4 * m.length + 4 * maxReply) + c.length := by
  have H := growth I f n z t m
  unfold GuessCircuitRoot.start
  dsimp only
  split
  · rw [live]
    exact Nat.add_le_add_right H _
  · rw [empty]
    omega

theorem one (j : ℕ) (a : Place) (h : List (Bits k)) :
    sizeOfPlace ((step P₀ A n k ((R₀).valid n) z j a).output h) ≤
      sizeOfPlace a + increment I d A n := by
  rcases a with _ | ⟨t,c⟩
  · exact Nat.le_add_right _ _
  change sizeOfPlace (OwfCommit.ContinuationTrial.destination (interpreter.circuit P₀ A n)
      P₀ n ((R₀).valid n) z t ((send A n k j t c).output h)) ≤ _
  cases e : (send A n k j t c).output h with
  | none =>
    change 1 ≤ _
    unfold increment
    omega
  | some p =>
    rcases p with ⟨m,d'⟩
    obtain ⟨M,D⟩ := SenderCircuitPlan.lengths A n k P₀ j t c h e
    apply (launch I f n z t m d').trans
    rw [live]
    unfold increment
    omega

theorem many (j : ℕ) (a : Place) (l : ℕ) (h : List (Bits k)) :
    sizeOfPlace ((span P₀ A n k ((R₀).valid n) z j a l).output h) ≤
      sizeOfPlace a + l * increment I d A n := by
  induction l generalizing h with
  | zero => simp [span,ResponseSamplerLocal.constant]
  | succ l ih =>
    rw [span,Nat.succ_mul,← Nat.add_assoc]
    exact (one I f A n k z (j+l) _ (h.drop l)).trans (Nat.add_le_add_right (ih (h.take l)) _)

end
end OwfCommit.GuessCircuitSize
