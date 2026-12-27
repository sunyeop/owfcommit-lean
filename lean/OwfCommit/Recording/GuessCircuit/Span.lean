import OwfCommit.Recording.GuessCircuit.Step
import OwfCommit.Recording.GuessCircuit.Size
import OwfCommit.Recording.ResponseSampler.Loop

/-! Uniform replay of any contiguous public receiver interval by a finite classical controller. -/
namespace OwfCommit.GuessCircuitSpan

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
set_option maxHeartbeats 230000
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

open GuessCircuitSize (increment sizeOfPlace)
open ResponseSamplerLoop (Iterate loop atTick)
open MeasuredProgramPlan (Plan)

theorem loop_eq (P : BitProtocol) (A : Program) (n k : ℕ) (live : Transcript → Bool)
    (z : Bits (P.receiverCoins n)) (j : ℕ) (a : Place) (len : ℕ) :
    span P A n k live z j a len =
      loop a 1 (fun i => step P A n k live z (j+i)) len := by
  induction len with
  | zero => rfl
  | succ l ih => rw [span,loop,ih,Nat.mul_one]

variable {X : Type} {r n k j : X → ℕ} {u c m : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {z : ∀ x, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n x))}


open WordAlgorithmRelease
open StackProgramCode StackProgramUnary StackProgramCompose

theorem widths {a : ℕ → ℕ} (H : WidthCode a) : Poly id a := by
  have input : Fits id (digits id) := fit.mpr (self _)
  exact size input (WordAlgorithmWidth.invoke H input (identity _ _))

include C W in
theorem replies (N : Poly r n) : Poly r (fun x => HonestReplyWidth.bound I.wire d (n x)) := by
  have q : Poly id (HonestReplyWidth.bound I.wire d) :=
    HonestReplyWidth.polynomial_index I (widths C.indexWidth) (widths C.inputWidth) (widths W)
  exact (q.restrict n).raise N

include C W in
theorem budget (N : Poly r n) : Poly r (fun x => increment I d A (n x)) :=
  ((const _ 16).add ((const _ 5).mul (N.fuel (SenderMachine.observer A)))).add
    ((const _ 4).mul (replies C W N))

include hf C W in
theorem serves {v : X → Place} {l : X → ℕ} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j)) (L : Computes r u (digits l))
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u (fun x => place (v x))) :
    Serves r u (fun x => span P₀ A (n x) (k x) ((R₀).valid (n x)) (z x) (j x) (v x) (l x))
      l (fun _ => place) := by
  let cmd := fun x i => step P₀ A (n x) (k x) ((R₀).valid (n x)) (z x) (j x + i)
  have B := budget C W A (size input N)
  have iter : Iterate r u v l (fun _ => 1) cmd (fun _ => place) := by
    refine ⟨L,K,number input 1,V,?_,?_⟩
    · have seed := size input (HonestImplementationBits.len input V)
      refine ⟨_,seed.add ((size input L).mul B),?_⟩
      intro x m h lt _
      unfold atTick cmd
      rw [← loop_eq]
      exact (GuessCircuitSize.many I f A (n x) (k x) (z x) (j x) (v x) m _).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ lt.le) _)
    · intro Y s w a m y H _ M Yc
      exact GuessCircuitStep.serves hf C W A (z := fun i => z (a i)) (v := y) H.fit
        (H.get N) (H.get K) (plus H.fit (H.get J) M) (H.get Z) Yc
  exact ResponseSamplerOption.replace (ResponseSamplerLoop.serves iter)
    (fun x => loop_eq ..) (fun x => (Nat.mul_one _).symm)

end
end OwfCommit.GuessCircuitSpan
