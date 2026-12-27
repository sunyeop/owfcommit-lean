import OwfCommit.Recording.ResponseSampler.Law
import OwfCommit.OneWayness.Normalization.Input

/-! Classical rejection before any quantum experiment, including under nested fair tapes. -/
namespace OwfCommit.ResponseSamplerGuard

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open UniformInverter (inputWord QuantumCode)
open NormalizationInput
open LengthPreservingHashRead (point)
open TwoPhaseCommitment (splitTape)

variable {d w : ℕ → ℕ}

def Check (f : ∀ n, Bits (d n) → Bool) : Prop :=
  ∀ {X : Type} {r n : X → ℕ} {u : X → Word} {y : ∀ x, Bits (d (n x))},
    Fits r u → Computes r u (digits n) → Computes r u (fun x => List.ofFn (y x)) →
    Computes r u (fun x => [f (n x) (y x)])

variable {f : ∀ n, Bits (d n) → Bool}

def keep (f : ∀ n, Bits (d n) → Bool) (w : ℕ → ℕ) :
    ∀ n, Bits (d n + w n) → Bool :=
  fun n v => f n (splitTape (d n) (w n) v).1

theorem suffix (A : Check f) (W : WidthCode w) : Check (keep f w) := by
  intro X r n u y fit N V
  have T := WordAlgorithmWidth.invoke W fit N
  have L := (pieces (a := fun x => d (n x)) (v := y) fit T V).1
  exact A (y := fun x => (splitTape (d (n x)) (w (n x)) (y x)).1) fit N L

theorem call (A : Check f) (Q : QuantumCode d) :
    ∃ R : QuantumCode d, ∀ n m v, point R n m v =
      if f n v then point Q n m v else PMF.pure none := by
  obtain ⟨fit,N,V⟩ := inputs Q.inputPolynomial
  have B := A (y := fun x : Input d => x.2) fit N V
  have S := (WordAlgorithmTotal.machine fit Q.machine (packet fit N V) N).2.1
  have T := byBit fit B S (literal fit [])
  obtain ⟨M,exec⟩ := machine T (fits_of_computes T fit)
  let R : QuantumCode d := ⟨M,Q.layout,Q.mode,Q.inputPolynomial⟩
  refine ⟨R,fun n m v => ?_⟩
  obtain ⟨a,ok,res⟩ := exec ⟨n,v⟩
  have parse : R.parsed n v = if f n v then Q.parsed n v else none := by
    change R.machine.run n (inputWord n v) = some a at ok
    change a.output = if f n v then
      WordAlgorithmTotal.output (Q.machine.run n (inputWord n v)) else [] at res
    rw [QuantumCode.parsed,ok,QuantumCode.parsed]
    simp only [Option.bind_some,res]
    cases f n v <;> cases Q.machine.run n (inputWord n v) <;> rfl
  rw [point,parse]
  cases f n v <;> rfl

/-- Invalid inputs fail even when a test explicitly accepts failure. -/
theorem guard (A : Check f) (P : Code backend d) :
    ∃ Q : Code backend d, ∀ n m v, observe Q n m v =
      if f n v then observe P n m v else PMF.pure none := by
  induction P with
  | call P =>
    obtain ⟨Q,h⟩ := call A P
    exact ⟨.call Q,h⟩
  | fair hd hw W P ih =>
    obtain ⟨Q,h⟩ := ih (suffix A W)
    refine ⟨.fair hd hw W Q,fun n m v => ?_⟩
    simp only [observe,h,keep,split_append]
    cases f n v <;> simp

end
end OwfCommit.ResponseSamplerGuard
