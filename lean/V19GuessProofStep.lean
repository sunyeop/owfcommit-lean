import V19GuessProofFrame

/-! Generate a single public receiver step, including the abort branch, from its input frame. -/
namespace OwfCommit.V19GuessProofStep

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofSub
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width)
open V19FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open V19ResponderProofOption (encode)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (fixed transform)
open V19RoutineProofScan (project wrap)
open V19RoutineProofTrace (record)
open V19UniformSender (interpreter memory)
open V19GuessProofPrefix (Place step span)
open V19SendProofPlan (send)
open private OwfCommit.V19NativeTrial.destination from V19NativeTrial
open V19CircuitProofPacket (cat)
open V19RoutineProofRelease V19StackProofCode V19StackProofCompose
open V19GuessProofFrame (place placeData format parse unpack report reportData sent)

variable {X : Type} {r n k j : X → ℕ} {u c m : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "S₀" => V19Grid.schedule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "R₀" => V19Abort.rule I.wire f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {z : ∀ x, Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n x))}

include hf C W in
theorem start (input : Fits r u) (N : Computes r u (digits n))
    (Z : Computes r u (fun x => List.ofFn (z x))) (T : History r u t)
    (M : Computes r u m) (U : Computes r u c) :
    Computes r u (fun x => place (V19GuessProofRoot.start S₀ R₀ (n x) (z x) (t x) (m x) (c x))) := by
  have L := V19HonestProofReceiver.reply hf C W input N T Z M
  have H := V19RoutineProofHistory.concat input T (V19RoutineProofHistory.singleton input M L)
  have live := V19HonestProofStop.valid hf C W input N H
  have yes := cat input (literal input [true]) (format input H U)
  apply (byBit input live yes (literal input [false])).output
  intro x
  unfold V19GuessProofRoot.start
  dsimp only
  split <;> simp [place,encode]

include hf C W in
theorem move {o : X → Option (Message × Message)} (input : Fits r u) (N : Computes r u (digits n))
    (Z : Computes r u (fun x => List.ofFn (z x))) (T : History r u t)
    (H : Computes r u (fun x => report (o x))) :
    Computes r u (fun x => place (OwfCommit.V19NativeTrial.destination
      (interpreter.circuit P₀ A (n x)) P₀ (n x) ((R₀).valid (n x)) (z x) (t x) (o x))) := by
  apply V19ResponderProofOption.byCode (e := fun _ => reportData) (o := o) input H
  · intro Y a p h Q
    obtain ⟨M,U⟩ := unpack (p := p) (input.restrict a) Q
    have S := start hf C W (z := fun y => z (a y)) (input.restrict a) (N.restrict a)
      (Z.restrict a) (T.restrict a) M U
    apply S.output
    intro y
    rw [h y]
    rfl
  · intro Y a h
    apply (literal (input.restrict a) [false]).output
    intro y
    rw [h y]
    rfl

include hf C W in
theorem serves {v : X → Place} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u (fun x => place (v x))) :
    Serves r u (fun x => step P₀ A (n x) (k x) ((R₀).valid (n x)) (z x) (j x) (v x))
      (fun _ => 1) (fun _ => place) := by
  apply V19ResponderProofOption.serves (e := fun _ => placeData) (o := v) input V
  · intro Y s w a p L e F
    obtain ⟨T,U⟩ := parse (p := p) L.fit F
    have R := sent A L.fit (L.get N) (L.get K) (L.get J) T U
    refine V19ResponderProofOption.replace (transform
      (fun y => OwfCommit.V19NativeTrial.destination (interpreter.circuit P₀ A (n (a y)))
        P₀ (n (a y)) ((R₀).valid (n (a y))) (z (a y)) (p y).1)
      (b := fun _ => place) R ?_) ?_ (fun _ => rfl)
    · intro B b w' q o H O
      exact move hf C W A (z := fun x => z (a (q x))) (o := o) H.fit (H.get (L.get N))
        (H.get (L.get Z)) (H.get T) O
    · intro y
      rw [e y]
      rfl
  · intro Y s w a L e
    have R := V19ResponderProofOption.failed (d := fun y => memory A (n (a y)))
      (k := fun y => k (a y)) (t := fun _ => 1) (f := fun _ => placeData) L.fit
    refine V19ResponderProofOption.replace R ?_ (fun _ => rfl)
    intro y
    rw [e y]
    rfl

end
end OwfCommit.V19GuessProofStep
