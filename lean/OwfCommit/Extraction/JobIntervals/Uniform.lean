import OwfCommit.Extraction.JobIntervals.Space
import OwfCommit.Extraction.JobIntervals.Step

/-! Polynomial-space uniform controllers for the two nested loops. -/
namespace OwfCommit.SourceJobUniform

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmMul (times)
open WordAlgorithmSub (minus)
open WordAlgorithmRelease (literal)
open WordAlgorithmHistory (History)
open GateArithmeticPacket (cat)
open WordAlgorithmScan (wrap project)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode byCode failed)
open HonestSuffixCode (point sent)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program)
open ResponseSamplerCompose (thenDo transform)
open SourceJob (relay exchange act tick rows plan block)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {X : Type} {r n k j offset count m w : X → ℕ} {u v : X → Word}
    {q : X → SourceJob.State}

local notation "rule₀" => ExchangeGrammar.rule I.wire f
include hf C W

open ResponseSamplerLoop (Iterate)
open WordAlgorithmGrowth (Poly)
open SourceJobSpace (charge)

omit hf C W in
theorem capacity (input : Fits r u) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) (L : Computes r u (digits w)) :
    Poly r (fun x => charge A (n x) (m x) (w x)) := by
  have obs := (SenderCircuitUniform.sizes A input N).2.2.1
  have total := plus input (plus input (plus input obs M) L) (number input 1)
  exact size input (times input (number input 24) total)

theorem inner (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits offset)) (M : Computes r u (digits m))
    (L : Computes r u (digits w)) (Q : Computes r u (fun x => encode point (q x))) :
    Iterate r u q m (fun _ => 3)
      (fun x => tick A (n x) (k x) rule₀ (offset x) (m x) (w x) 0)
      (fun _ => encode point) where
  count := M
  width := K
  period := number input 3
  seed := Q
  space := by
    have init := size input (HonestImplementationBits.len input Q)
    refine ⟨_,init.add ((size input M).mul (capacity A input N M L)),?_⟩
    intro x i h hi _
    exact SourceJobSpace.limit (q x) 3 _ _ _
      (SourceJobSpace.cost A (n x) (k x) rule₀ (PublicTheorem.protocol I.wire f)
        (offset x) (m x) (w x)) i hi.le (h.take (i*3))
  step a i y H _ J S :=
    SourceJobStep.step hf C W A (q := y) H.fit (H.get N) (H.get K)
      (H.get O) (H.get M) (H.get L) J S

theorem outer (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits offset)) (M : Computes r u (digits m))
    (L : Computes r u (digits w)) (B : Computes r u (digits count))
    (Q : Computes r u (fun x => encode point (q x))) :
    Iterate r u q count (fun x => m x*3)
      (fun x => block A (n x) (k x) rule₀ (offset x) (m x) (w x))
      (fun _ => encode point) where
  count := B
  width := K
  period := times input M (number input 3)
  seed := Q
  space := by
    have init := size input (HonestImplementationBits.len input Q)
    have job := (size input M).mul (capacity A input N M L)
    refine ⟨_,init.add ((size input B).mul job),?_⟩
    intro x i h hi _
    exact SourceJobSpace.limit (q x) (m x*3)
      (block A (n x) (k x) rule₀ (offset x) (m x) (w x)) (count x) _
      (fun l _ => SourceJobSpace.span A (n x) (k x) rule₀
        (PublicTheorem.protocol I.wire f) (offset x+l*(2*m x)) (m x) (w x))
      i hi.le (h.take (i*(m x*3)))
  step a i y H _ J S := by
    have start := plus H.fit (H.get O) (times H.fit J (times H.fit (number H.fit 2) (H.get M)))
    exact ResponseSamplerLoop.serves (inner hf C W A (q := y) H.fit (H.get N) (H.get K)
      start (H.get M) (H.get L) S)

theorem serves (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits offset)) (M : Computes r u (digits m))
    (L : Computes r u (digits w)) (B : Computes r u (digits count))
    (Q : Computes r u (fun x => encode point (q x))) :
    Serves r u (fun x => plan A (n x) (k x) rule₀ (offset x) (m x) (w x) (count x) (q x))
      (fun x => count x*(m x*3)) (fun _ => encode point) :=
  ResponseSamplerLoop.serves (outer hf C W A input N K O M L B Q)

end
end OwfCommit.SourceJobUniform
