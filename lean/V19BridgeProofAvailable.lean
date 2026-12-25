import V19BridgeProofProgram
import V19BridgeProofReserve

/-! Independent first and terminal constructions may use different widths.
Only the last one computes extra storage. The compiler inserts this storage
at startup and carries it unchanged across the external conversation. -/
namespace OwfCommit.V19BridgeProofAvailable
open Filter ArgumentReduction V19SharedOpeningProgram
open V19OpeningRequestBudget (requests_polynomial)
open V19BridgeProofCode (Boot Last)
open V19BridgeProofProgram (EndInput Initial Receives Terminal shared)
open V19BridgeProofJobs (WritesBoot)
open V19BridgeProofTransfer (Ends transfer)
open V19UniformSender (width)
open V19RoutineProofCalc (Computes)
open V19RoutineProofJoin (digits)
open V19GateStream (unary)
open HonestArgumentCost (Polynomial)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  (A : Program R)
local notation "ref" => fun n => V19OpeningMachineSender.circuit A n D key f
local notation "p" => width A.toHardware
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "J" => V19UniformSender.interpreter

def Begins : Prop :=
  ∃ b : ∀ n, Boot (p n), WritesBoot id b ∧
    ∀ᶠ n in atTop, (b n).run = (((ref) n).send 0 [] []).run ((ref) n).initial

def Closes (t : ℕ) : Prop :=
  ∃ (loss : ℕ) (k : ℕ → ℕ), Computes id unary (digits k) ∧
    ∃ z : ∀ e : EndInput D key f A, Last (p e.n + k e.n),
      Receives D key f A k z ∧ Terminal D key f A k z loss t

theorem ends (keyWidth : Polynomial key.width) (hash : Polynomial F.input) (image : Polynomial d)
    (first : ∀ a, Begins D key f a) (last : ∀ a t, Closes D key f a t) :
    Ends D key f := by
  intro a t
  obtain ⟨b,wb,ok⟩ := first a
  obtain ⟨loss,k,K,z,wz,finish⟩ := last a t
  let b' := fun n => V19BridgeProofSeed.add (b n) (k n)
  have initial : Initial D key f a k b' := by
    filter_upwards [ok] with n h
    exact (V19BridgeProofSeed.run (b n) (k n)).trans (by rw [h]; rfl)
  have size := requests_polynomial D key f a keyWidth hash image
  obtain ⟨cap,h⟩ := shared D key f a k size b' z (V19BridgeProofReserve.boot b wb K) wz initial finish
  exact ⟨cap,loss,h⟩

theorem reduction (keyWidth : Polynomial key.width) (hash : Polynomial F.input)
    (image : Polynomial d) (first : ∀ a, Begins D key f a) (last : ∀ a t, Closes D key f a t) :
    V19OpeningAdvantage.FrequentlyTransfers D U gen len J key f :=
  transfer D key f keyWidth hash image (ends D key f keyWidth hash image first last)

end
end OwfCommit.V19BridgeProofAvailable
