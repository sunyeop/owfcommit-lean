import V19JobProof

/-! Uniform generation of a guarded exchange and the paired exchanges
following a freshly measured triangular row. -/
namespace OwfCommit.V19JobProofStep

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


theorem check {o : X → Option (Message × Message)} {t : X → Transcript}
    (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u v) (E : Computes r u (fun i => V19SendProofObserver.encode (o i))) :
    Computes r u (fun i => encode point (relay rule₀ (n i) (t i) (v i) (o i))) := by
  have R := E.output (w := fun i => encode sent (o i)) (fun i => V19TailProofCode.sent_eq _)
  apply byCode (o := o) (e := fun _ => sent) input R
  · intro Y a p h P
    have D := input.restrict a
    obtain ⟨M,U⟩ := project (v := fun y => (p y).1) (w := fun y => (p y).2) D P
    have G := V19HonestProofBits.both D
      (V19HonestProofStop.valid hf C W D (N.restrict a) (T.restrict a))
      (V19HonestProofNext.sender hf C W D (N.restrict a) (T.restrict a) M)
    have B := V19RoutineProofBit.byBit D G (V.restrict a) (literal D [])
    have T' := V19RoutineProofHistory.concat D (T.restrict a)
      (V19RoutineProofHistory.singleton D M B)
    have U' := V19HonestProofStop.valid hf C W D (N.restrict a) T'
    have out := cat D (literal D [true]) (cat D (wrap D T') U)
    apply (V19RoutineProofBit.byBit D U' out (literal D [false])).output
    intro y
    rw [h y]
    simp only [relay]
    split <;> split <;> rfl
  · intro Y a h
    exact (literal (input.restrict a) [false]).output (fun i => by rw [h i]; rfl)

theorem one (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (V : Computes r u v) (Q : Computes r u (fun x => encode point (q x))) :
    Serves r u (fun x => exchange A (n x) (k x) rule₀ (j x) (v x) (q x))
      (fun _ => 1) (fun _ => encode point) := by
  apply V19ResponderProofOption.serves (o := q) (e := fun _ => point) input Q
  · intro Y s z a y D h E
    simp only [h,exchange]
    obtain ⟨T,U⟩ := V19TailProofCode.fields (q := y) D.fit E
    have H := V19SendProofServe.send A D.fit (D.get N) (D.get K) (D.get J) T U
    apply transform (fun x => relay rule₀ (n (a x)) (y x).1 (v (a x))) H
    intro Z l b g w L O
    exact check hf C W L.fit ((D.trans L).get N) (L.get T) ((D.trans L).get V) O
  · intro Y s z a D h
    simp only [h,exchange]
    exact failed D.fit

theorem pair (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (V : Computes r u v) (Q : Computes r u (fun x => encode point (q x))) :
    Serves r u (fun x => V19ResponderProofLocal.bind
      (exchange A (n x) (k x) rule₀ (j x) (v x) (q x)) 1
      (exchange A (n x) (k x) rule₀ (j x+1) [])) (fun _ => 2) (fun _ => encode point) := by
  apply thenDo (m := fun _ => 1) (fun x => exchange A (n x) (k x) rule₀ (j x+1) [])
    (one hf C W A input N K J V Q) K (number input 1)
  intro Y s z a h D _ _ E
  exact one hf C W A D.fit (D.get N) (D.get K)
    (plus D.fit (D.get J) (number D.fit 1)) (literal D.fit []) E

theorem fresh {c pos : X → ℕ} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (P : Computes r u (digits pos)) (L : Computes r u (digits c))
    (Q : Computes r u (fun x => encode point (q x))) :
    Serves r u (fun x => act A (n x) (k x) rule₀ (j x) (pos x) (c x) (q x))
      (fun _ => 3) (fun _ => encode point) := by
  have D := V19TailProofCoins.serves input (V19SendProofUniform.sizes A input N).1 K L
  apply thenDo (m := fun _ => 2) (fun x (y : Bits (c x)) =>
    V19ResponderProofLocal.bind
      (exchange A (n x) (k x) rule₀ (j x) (InteractiveHashing.encodeRow (pos x) y) (q x)) 1
      (exchange A (n x) (k x) rule₀ (j x+1) [])) D K (number input 1)
  intro Y s z a h H _ _ R
  let b := fun i => (V19TailProofCoins.draw (V19UniformSender.width A (n (a i))) (k (a i))
    (c (a i))).output (h i)
  have row : Computes s z (fun i => InteractiveHashing.encodeRow (pos (a i)) (b i)) :=
    cat H.fit (V19RoutineProofBit.uniformBits H.fit (H.get P) false)
      (cat H.fit (literal H.fit [true]) R)
  exact pair hf C W A (q := fun i => q (a i)) H.fit (H.get N) (H.get K) (H.get J) row (H.get Q)

theorem step (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (O : Computes r u (digits offset))
    (M : Computes r u (digits m)) (L : Computes r u (digits w))
    (J : Computes r u (digits j)) (Q : Computes r u (fun x => encode point (q x))) :
    Serves r u (fun x => tick A (n x) (k x) rule₀ (offset x) (m x) (w x) 0 (j x) (q x))
      (fun _ => 3) (fun _ => encode point) :=
  fresh hf C W A input N K (plus input O (times input (number input 2) J))
    (plus input (number input 0) J) (plus input L (minus input M (plus input J (number input 1)))) Q

end
end OwfCommit.V19JobProofStep
