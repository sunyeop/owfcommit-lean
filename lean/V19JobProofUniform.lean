import V19JobProofSpace
import V19JobProofStep

/-! Polynomial-space uniform controllers for the two nested loops. -/
namespace OwfCommit.V19JobProofUniform

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19RoutineProofRelease (literal)
open V19RoutineProofHistory (History)
open V19CircuitProofPacket (cat)
open V19RoutineProofScan (wrap project)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode byCode failed)
open V19TailProofCode (point sent)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program)
open V19ResponderProofCompose (thenDo transform)
open V19JobProof (relay exchange act tick rows plan block)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {X : Type} {r n k j offset count m w : X → ℕ} {u v : X → Word}
    {q : X → V19JobProof.State}

local notation "rule₀" => V19Abort.rule I.wire f
include hf C W

open V19ResponderProofLoop (Iterate)
open V19RoutineProofGrowth (Poly)
open V19JobProofSpace (charge)

omit hf C W in
theorem capacity (input : Fits r u) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) (L : Computes r u (digits w)) :
    Poly r (fun x => charge A (n x) (m x) (w x)) := by
  have obs := (V19SendProofUniform.sizes A input N).2.2.1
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
    have init := size input (V19HonestProofBits.len input Q)
    refine ⟨_,init.add ((size input M).mul (capacity A input N M L)),?_⟩
    intro x i h hi _
    exact V19JobProofSpace.limit (q x) 3 _ _ _
      (V19JobProofSpace.cost A (n x) (k x) rule₀ (V19PublicTheorem.protocol I.wire f)
        (offset x) (m x) (w x)) i hi.le (h.take (i*3))
  step a i y H _ J S :=
    V19JobProofStep.step hf C W A (q := y) H.fit (H.get N) (H.get K)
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
    have init := size input (V19HonestProofBits.len input Q)
    have job := (size input M).mul (capacity A input N M L)
    refine ⟨_,init.add ((size input B).mul job),?_⟩
    intro x i h hi _
    exact V19JobProofSpace.limit (q x) (m x*3)
      (block A (n x) (k x) rule₀ (offset x) (m x) (w x)) (count x) _
      (fun l _ => V19JobProofSpace.span A (n x) (k x) rule₀
        (V19PublicTheorem.protocol I.wire f) (offset x+l*(2*m x)) (m x) (w x))
      i hi.le (h.take (i*(m x*3)))
  step a i y H _ J S := by
    have start := plus H.fit (H.get O) (times H.fit J (times H.fit (number H.fit 2) (H.get M)))
    exact V19ResponderProofLoop.serves (inner hf C W A (q := y) H.fit (H.get N) (H.get K)
      start (H.get M) (H.get L) S)

theorem serves (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits offset)) (M : Computes r u (digits m))
    (L : Computes r u (digits w)) (B : Computes r u (digits count))
    (Q : Computes r u (fun x => encode point (q x))) :
    Serves r u (fun x => plan A (n x) (k x) rule₀ (offset x) (m x) (w x) (count x) (q x))
      (fun x => count x*(m x*3)) (fun _ => encode point) :=
  V19ResponderProofLoop.serves (outer hf C W A input N K O M L B Q)

end
end OwfCommit.V19JobProofUniform
