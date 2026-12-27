import OwfCommit.Recording.GuessCircuit.Frame

/-! Generate a single public receiver step, including the abort branch, from its input frame. -/
namespace OwfCommit.GuessCircuitStep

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
set_option maxHeartbeats 240000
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
open WordAlgorithmRelease StackProgramCode StackProgramCompose
open GuessCircuitFrame (place placeData format parse unpack report reportData sent)

variable {X : Type} {r n k j : X → ℕ} {u c m : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {z : ∀ x, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n x))}

include hf C W in
theorem start (input : Fits r u) (N : Computes r u (digits n))
    (Z : Computes r u (fun x => List.ofFn (z x))) (T : History r u t)
    (M : Computes r u m) (U : Computes r u c) :
    Computes r u (fun x => place (GuessCircuitRoot.start S₀ R₀ (n x) (z x) (t x) (m x) (c x))) := by
  have L := HonestImplementationReceiver.reply hf C W input N T Z M
  have H := WordAlgorithmHistory.concat input T (WordAlgorithmHistory.singleton input M L)
  have live := HonestImplementationStop.valid hf C W input N H
  have yes := cat input (literal input [true]) (format input H U)
  apply (byBit input live yes (literal input [false])).output
  intro x
  unfold GuessCircuitRoot.start
  dsimp only
  split <;> simp [place,encode]

include hf C W in
theorem move {o : X → Option (Message × Message)} (input : Fits r u) (N : Computes r u (digits n))
    (Z : Computes r u (fun x => List.ofFn (z x))) (T : History r u t)
    (H : Computes r u (fun x => report (o x))) :
    Computes r u (fun x => place (OwfCommit.ContinuationTrial.destination
      (interpreter.circuit P₀ A (n x)) P₀ (n x) ((R₀).valid (n x)) (z x) (t x) (o x))) := by
  apply ResponseSamplerOption.byCode (e := fun _ => reportData) (o := o) input H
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
  apply ResponseSamplerOption.serves (e := fun _ => placeData) (o := v) input V
  · intro Y s w a p L e F
    obtain ⟨T,U⟩ := parse (p := p) L.fit F
    have R := sent A L.fit (L.get N) (L.get K) (L.get J) T U
    refine ResponseSamplerOption.replace (transform
      (fun y => OwfCommit.ContinuationTrial.destination (interpreter.circuit P₀ A (n (a y)))
        P₀ (n (a y)) ((R₀).valid (n (a y))) (z (a y)) (p y).1)
      (b := fun _ => place) R ?_) ?_ (fun _ => rfl)
    · intro B b w' q o H O
      exact move hf C W A (z := fun x => z (a (q x))) (o := o) H.fit (H.get (L.get N))
        (H.get (L.get Z)) (H.get T) O
    · intro y
      rw [e y]
      rfl
  · intro Y s w a L e
    have R := ResponseSamplerOption.failed (d := fun y => memory A (n (a y)))
      (k := fun y => k (a y)) (t := fun _ => 1) (f := fun _ => placeData) L.fit
    refine ResponseSamplerOption.replace R ?_ (fun _ => rfl)
    intro y
    rw [e y]
    rfl

end
end OwfCommit.GuessCircuitStep
