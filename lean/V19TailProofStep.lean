import V19TailProofPivot
import V19TailProof

/-! Generate one scheduled row and its two adaptive sends. Row length
is determined by the remaining number of pivots. -/
namespace OwfCommit.V19TailProofStep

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

open V19TailProofLoop (State act emit tick)
open V19TailProof (stage)
open V19ResponderProofLocal (map)
open V19RoutineProofBit (uniformBits)
open V19RoutineProofSub (minus)
open InteractiveHashing (encodeRow)

section
variable {X : Type} {r c : X → ℕ} {u prior : X → Word}
    {o : X → Option (Bool × V19TailProofCode.Point)}

theorem extend (x : ∀ i, Bits (c i)) (input : Fits r u)
    (S : Computes r u prior) (R : Computes r u (fun i => List.ofFn (x i)))
    (E : Computes r u (fun i => encode V19TailProofCode.entry (o i))) :
    Computes r u (fun i => encode V19TailProofCode.cell (emit (prior i) (x i) (o i))) := by
  apply byCode (o := o) (e := fun _ => V19TailProofCode.entry) input E
  · intro Y a y h A
    have D := input.restrict a
    obtain ⟨B,Q⟩ := V19TailProofCode.entryParts (b := y) D A
    have T := cat D (S.restrict a) (cat D (R.restrict a) B)
    exact (cat D (literal D [true]) (cat D (wrap D T) Q)).output (fun i => by rw [h i]; rfl)
  · intro Y a h
    exact (literal (input.restrict a) [false]).output (fun i => by rw [h i]; rfl)

end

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

theorem fresh {c : X → ℕ} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (O : Computes r u (digits offset)) (L : Computes r u (digits c))
    (P : Computes r u (digits pos)) (Q : Computes r u (fun x => point (q x)))
    (S : Computes r u v) :
    Serves r u (fun x => act (stage A (n x) (k x) (valid₀ (n x)) (offset x))
      (c x) (pos x) (some (v x,q x))) (fun _ => 3) (fun _ => encode cell) := by
  have D := V19TailProofCoins.serves input (V19SendProofUniform.sizes A input N).1 K L
  apply thenDo (m := fun _ => 2) (fun x (y : Bits (c x)) =>
    map (stage A (n x) (k x) (valid₀ (n x)) (offset x) (pos x) (q x) (encodeRow (pos x) y))
      (emit (v x) y)) D K (number input 1)
  intro Y s z a h H _ _ R
  let b := fun i => (V19TailProofCoins.draw (V19UniformSender.width A (n (a i))) (k (a i))
    (c (a i))).output (h i)
  have row : Computes s z (fun i => encodeRow (pos (a i)) (b i)) :=
    cat H.fit (uniformBits H.fit (H.get P) false) (cat H.fit (literal H.fit [true]) R)
  have U := V19TailProofPivot.bit hf C W A (q := fun i => q (a i))
    H.fit (H.get N) (H.get K) (H.get O) (H.get P) (H.get Q) row
  apply transform (fun i => emit (v (a i)) (b i)) U
  intro Z t l g y G E
  exact extend (o := y) (fun i => b (g i)) G.fit ((H.trans G).get S) (G.get R) E

theorem one {o : X → State Point}
    (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits offset)) (M : Computes r u (digits m))
    (L : Computes r u (digits w)) (P : Computes r u (digits pos))
    (J : Computes r u (digits j)) (S : Computes r u (fun x => encode cell (o x))) :
    Serves r u (fun x => tick (stage A (n x) (k x) (valid₀ (n x)) (offset x))
      (m x) (w x) (pos x) (j x) (o x)) (fun _ => 3) (fun _ => encode cell) := by
  have B := plus input L (minus input M (plus input J (number input 1)))
  have T := plus input P J
  apply V19ResponderProofOption.serves (o := o) (e := fun _ => cell) input S
  · intro Y s z a y H h D
    obtain ⟨V,Q⟩ := V19TailProofCode.parts (a := y) H.fit D
    simp only [h]
    exact fresh hf C W A (q := fun i => (y i).2) H.fit (H.get N) (H.get K)
      (H.get O) (H.get B) (H.get T) Q V
  · intro Y s z a H h
    simp only [h,tick,act]
    exact failed H.fit

end
end OwfCommit.V19TailProofStep
