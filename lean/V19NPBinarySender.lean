import V19NPEncodedProgram
import V19NPResponseCapacity
import V19NPAddressedOutput
import V19NativeOutputPadding
import V19NPLeafReadout
import V19NPStreamFailure

/-! Use the binary row, edge and within-leaf coordinate as the actual
output basis of the sender. A separate flag contains the old rejection channel. -/
namespace OwfCommit.V19NPBinarySender
open ClassicalInteraction ArgumentReduction ProverInstruments NativeSenderOpening Filter
open V19NPEncodedProgram V19NPRowRegister V19NPRowCodec
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (U : Family R) (D : WitnessPreservingReduction K R)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)
  (key : V19Grid.KeyWire F) (f : FunctionFamily d) (A : U.Program) (n : ℕ)
  (W : Widths (U.Control A n))
local notation "wire" => V19PublicTheorem.protocol key f
local notation "family" => V19NPGenerator.install U gens
local notation "slotCount" => V19NPGenerator.slots U gens D lengths A n
local notation "slotBits" => V19NPGenerator.coinCount U gens D lengths A n
local notation "capacity" => rowWidth U D gens lengths key f A n W
local notation "allRows" => bounded (address W.codec) capacity

structure Workspace where
  responseBits : ℕ
  memoryBits : ℕ
  memory : (gens A n).memory ≤ 2^memoryBits

variable (S : Workspace U gens A n)
local notation "T" => V19NPResponseCapacity.register family A wire n allRows S.responseBits
local notation "raw" => V19NPStreamFailure.projectiveCircuit U A n T D gens lengths key f

/-- Only positive-probability rows of the original prover need to fit. -/
def ReachedFits : Prop := ∀ r ∈ V19NPReachableRows.table U D A wire n gens, ∀ h : (allRows).admits r,
  V19NPLeafWidth.rowWorkspace family A wire n allRows ⟨r,h⟩ ≤ 2^S.responseBits

private theorem leafFits (q : Fin slotCount × (T).Key) :
    (V19NPRegisteredOpening.leaf family A wire n T q).dim ≤ 2^(S.responseBits+2) := by
  calc
    _ ≤ 3 * V19NPLeafWidth.rowWorkspace family A wire n T q.2 :=
      V19NPLeafWidth.liveLabels_dim_le family A wire n T q
    _ ≤ 3 * 2^S.responseBits := Nat.mul_le_mul_left _ (V19NPResponseCapacity.workspace family A wire n allRows S.responseBits q.2)
    _ ≤ 2^(S.responseBits+2) := by
      rw [pow_add,Nat.mul_comm (2^S.responseBits) (2^2)]
      exact Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)

local notation "place" => V19NPAddressedOutput.outputEmbedding family A wire n T W.codec
  slotCount slotBits capacity (S.responseBits+2) (Nat.le_refl _) (fun r => (V19NPResponseCapacity.forget family A wire n allRows S.responseBits r).property.1)
  (leafFits U D gens lengths key f A n W S) (gens A n).memory S.memoryBits S.memory
local notation "lookup" => V19NPAddressedOutput.outputLookup family A wire n T W.codec
  slotCount slotBits capacity (S.responseBits+2) (Nat.le_refl _) (fun r => (V19NPResponseCapacity.forget family A wire n allRows S.responseBits r).property.1)
  (leafFits U D gens lengths key f A n W S) (gens A n).memory S.memoryBits S.memory

def circuit : Circuit := V19NativeOutputPadding.circuit raw place lookup

local notation "C" => circuit U D gens lengths key f A n W S

/-- This is the dimension of the actual binary output register. -/
theorem output : (C).output = 2^(1 + max (slotBits + (capacity + (S.responseBits+2))) S.memoryBits) := by
  rfl

/-- The installed measurement on the binary register uses the coherent
or recorded row projector, plus a rejecting outcome on unused words. -/
theorem readout (t : Transcript) (c : (C).Control) :
    (C).distinguish t c = V19NativeOutputPadding.instrument place
      ((V19NPLeafReadout.sharedPlan family A wire n T slotCount).pad (raw).memory).instrument := rfl

def encoding : V19NativeSenderEncoding.Encoding raw C :=
  V19NativeOutputPadding.encoding raw place lookup
    (V19NPAddressedOutput.outputLookup_embedding family A wire n T W.codec slotCount slotBits capacity
      (S.responseBits+2) (Nat.le_refl _) (fun r => (V19NPResponseCapacity.forget family A wire n allRows S.responseBits r).property.1) (leafFits U D gens lengths key f A n W S)
      (gens A n).memory S.memoryBits S.memory)

theorem gap (B : Bounds U D gens key f A n W) (size : ReachedFits U D gens lengths key f A n W S) :
    (test C wire n (V19UniformPublicStop.live key f wire n)).signedGap wire n =
      V19NPStreamReduction.expectedGap D U gens lengths key f A n := by
  apply ((encoding U D gens lengths key f A n W S).gap wire n _).trans
  rw [V19NPStreamFailure.projectiveCircuit_eq]
  apply (V19NPStreamFailure.circuit_signedGap U A n T D gens lengths key f).trans
  apply V19NPRegisteredOpening.gap_eq
  intro r reached
  have admitted := covers U D gens lengths key f A n W B r reached
  exact V19NPResponseCapacity.fits_of_reached family A wire n allRows S.responseBits r admitted (size r reached admitted)

open private OwfCommit.V19NPUniformCosts.poly_const OwfCommit.V19NPUniformCosts.poly_le
  OwfCommit.V19NPUniformCosts.poly_add OwfCommit.V19NPUniformCosts.poly_pow from V19NPUniformCosts
open private OwfCommit.V19NPGenerator.vertexBound from V19NPGenerator
open HonestArgumentCost (Polynomial)

/-- Polynomial native message, control, response and memory widths imply
a polynomial number of qubits in the actual addressed output. -/
theorem polynomial_output (widths : ∀ n, Widths (U.Control A n)) (spaces : ∀ n, Workspace U gens A n)
    (messages : Polynomial (fun n => (widths n).message))
    (control : Polynomial (fun n => (widths n).control)) (rounds : Polynomial (wire).rounds)
    (response : Polynomial (fun n => (spaces n).responseBits)) (reserve : Polynomial (fun n => (spaces n).memoryBits)) :
    Polynomial (fun n => Nat.clog 2 (circuit U D gens lengths key f A n (widths n) (spaces n)).output) := by
  let v := (OwfCommit.V19NPGenerator.vertexBound U gens D lengths A).val
  have hg : Polynomial (V19NPGenerator.vertices U gens D lengths A) :=
    ⟨v.1+1,v.2,fun _ => le_rfl⟩
  have hj : Polynomial SequentialSoundness.logSquaredRounds :=
    ⟨1,2,fun n => by simpa only [Nat.one_mul] using SequentialSoundness.logSquaredRounds_le n⟩
  have memory : Polynomial (fun n => Nat.clog 2 ((gens A n).memory+1)) := by
    apply OwfCommit.V19NPUniformCosts.poly_le (OwfCommit.V19NPUniformCosts.poly_add reserve (OwfCommit.V19NPUniformCosts.poly_const 1))
    intro n
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ,Nat.mul_two]
    exact Nat.add_le_add (spaces n).memory (Nat.one_le_pow _ _ (by decide : 1 ≤ 2))
  have addressSize := V19NPCodecBounds.addressWidth_polynomial (lengths A) hg hj memory rounds messages control
  have hs : Polynomial (V19NPGenerator.coinCount U gens D lengths A) :=
    OwfCommit.V19NPUniformCosts.poly_le (OwfCommit.V19NPUniformCosts.poly_pow hg 2) (fun n =>
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le)
  have liveSize := OwfCommit.V19NPUniformCosts.poly_add hs
    (OwfCommit.V19NPUniformCosts.poly_add addressSize
      (OwfCommit.V19NPUniformCosts.poly_add response (OwfCommit.V19NPUniformCosts.poly_const 2)))
  apply OwfCommit.V19NPUniformCosts.poly_le (OwfCommit.V19NPUniformCosts.poly_add
    (OwfCommit.V19NPUniformCosts.poly_const 1) (OwfCommit.V19NPUniformCosts.poly_add liveSize reserve))
  intro n
  rw [output]
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.add_le_add_left
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

variable (J : Interpreter)

structure Compilation where
  widths : ∀ A n, Widths (U.Control A n)
  workspace : ∀ A n, Workspace U gens A n
  program : U.Program → J.Program
  bounds : ∀ A, ∀ᶠ n in atTop, Bounds U D gens key f A n (widths A n)
  reached : ∀ A, ∀ᶠ n in atTop, ReachedFits U D gens lengths key f A n (widths A n) (workspace A n)
  operations : ∀ A, ∀ᶠ n in atTop, Nonempty (V19NativeSenderEncoding.Encoding
    (circuit U D gens lengths key f A n (widths A n) (workspace A n)) (J.circuit wire (program A) n))

theorem Compilation.gap (cert : Compilation U D gens lengths key f J) (A : U.Program) :
    ∀ᶠ n in atTop, (test (J.circuit wire (cert.program A) n) wire n
      (V19UniformPublicStop.live key f wire n)).signedGap wire n = V19NPStreamReduction.expectedGap D U gens lengths key f A n := by
  filter_upwards [cert.bounds A,cert.reached A,cert.operations A] with n bounds size operations
  obtain ⟨registered⟩ := operations
  exact (registered.gap wire n _).trans (V19NPBinarySender.gap U D gens lengths key f A n _ _ bounds size)

end
end OwfCommit.V19NPBinarySender
