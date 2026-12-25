import V19TailProofCode

/-! Both exchanges of a pivot can be generated after reading the
preceding report. The failed prompt branch issues no further gates. -/
namespace OwfCommit.V19TailProofPivot

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofRelease (literal)
open V19RoutineProofTrace (record)
open V19RoutineProofHistory (History)
open V19CircuitProofPacket (cat)
open V19RoutineProofScan (wrap project)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode byCode)
open V19TailProofBit (Coord Sent single)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program)
open V19ResponderProofCompose (thenDo transform)
open V19ResponderProofOption (failed)
open V19TailProofCode (Point Report point cell entry payload)
open V19TailProofBit (relay exchange after pivot)

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {X : Type} {r n k j offset pos m w : X → ℕ} {u v : X → Word} {q : X → Point}

local notation "valid₀" => (V19Abort.rule I.wire f).valid
local notation "send₀" => V19SendProofPlan.send A

include hf C W

theorem first {shape : Message → Bool} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (Q : Computes r u (fun x => point (q x))) (V : Computes r u v)
    (S : V19TailProofCode.Shape shape) :
    Serves r u (fun x => exchange (send₀ (n x) (k x)) (valid₀ (n x)) (j x) (q x) (v x) shape)
      (fun _ => 1) (fun _ => encode cell) := by
  obtain ⟨T,U⟩ := V19TailProofCode.fields input Q
  have H := V19SendProofServe.send A input N K J T U
  apply transform (fun x => relay (valid₀ (n x)) (q x).1 (v x) shape) H
  intro Y s z a y D E
  exact V19TailProofCode.check hf C W D.fit (D.get N) (D.get T) (D.get V) S E

theorem next {o : X → Report} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (O : Computes r u (fun x => encode cell (o x))) :
    Serves r u (fun x => after (send₀ (n x) (k x)) (valid₀ (n x)) (j x) (o x))
      (fun _ => 1) (fun _ => encode cell) := by
  apply V19ResponderProofOption.serves (o := o) (e := fun _ => cell) input O
  · intro Y s z a y D h E
    simp only [h]
    exact first hf C W A (q := fun i => (y i).2) D.fit (D.get N) (D.get K)
      (plus D.fit (D.get J) (number D.fit 1)) (V19TailProofCode.parts (a := y) D.fit E).2
      (literal D.fit []) V19TailProofCode.unit
  · intro Y s z a D h
    simp only [h,after]
    exact failed D.fit

theorem pair (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (Q : Computes r u (fun x => point (q x))) (V : Computes r u v) :
    Serves r u (fun x => pivot (send₀ (n x) (k x)) (valid₀ (n x)) (j x) (q x) (v x))
      (fun _ => 2) (fun _ => encode cell) := by
  have H := first hf C W A input N K J Q V V19TailProofCode.empty
  apply thenDo (m := fun _ => 1)
    (fun x => after (send₀ (n x) (k x)) (valid₀ (n x)) (j x)) H K (number input 1)
  intro Y s z a h D _ _ E
  exact next hf C W A D.fit (D.get N) (D.get K) (D.get J) E

theorem bit (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (O : Computes r u (digits offset))
    (P : Computes r u (digits pos)) (Q : Computes r u (fun x => point (q x)))
    (V : Computes r u v) :
    Serves r u (fun x => V19TailProofBit.bit (send₀ (n x) (k x)) (valid₀ (n x)) (offset x)
      (pos x) (q x) (v x)) (fun _ => 2) (fun _ => encode entry) := by
  have J := plus input O (V19RoutineProofMul.times input (number input 2) P)
  apply transform (fun _ => V19TailProofBit.answer) (pair hf C W A input N K J Q V)
  intro Y s z a y D E
  exact V19TailProofCode.answer (o := y) D.fit E

end
end OwfCommit.V19TailProofPivot
