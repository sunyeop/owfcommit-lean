import V19EmitProofDecode
import V19EmitProofTest
import V19EmitProofPlan

/-! Serialize the actual row outcome for the surrounding adaptive
execution. Every test is classical on the measured environmental bits. -/
namespace OwfCommit.V19EmitProofReport

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofBit (byBit readBit)
open V19RoutineProofRelease (literal)
open V19RoutineProofPredicate (iteWord)
open V19RoutineProofSlice (drop join)
open V19CircuitProofPacket (cat)
open V19UniformSender (Program)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19PivotProofView (Fields)
open V19EmitProofNative (Inputs Accuracy design sizes)
open V19EmitProofCodec (coordinate output)
open V19EmitProofOutcome (Point)
open V19EmitProofCoin (Coin)
open V19EmitProofPlan (space post)
open V19EmitProofPost (fields workspace)
open V19EmitProofLookup (mark parts row)
open V19EmitProofTest (pattern saved test target)
open V19ResponderProofOption (encode flag)
open scoped Classical
noncomputable section
attribute [local irreducible] V19EmitProofCalls.capacity
set_option maxHeartbeats 1300000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r w : X → ℕ} {u : X → Word}

theorem refused {n : ℕ} (test : Prop) [Decidable test]
    (a : Option (V19CampaignProofNode.Row Point n)) :
    (if test then output a else [false]) = output (if test then a else none) := by
  split <;> rfl

theorem payload {h : ∀ x, Bits (w x)} {a : X → Bool} {o : X → Option Point}
    {y : ∀ x, Bits (w x+1)} (input : Fits r u)
    (H : Computes r u (fun x => List.ofFn (h x)))
    (A : Computes r u (fun x => [a x]))
    (Y : Computes r u (fun x => List.ofFn (y x)))
    (O : Computes r u (fun x => encode coordinate (o x))) :
    Computes r u (fun x => output ((o x).map fun q => (h x,a x,q,y x))) := by
  have present := flag (e := fun _ => coordinate) (o := o) input O
  have prefixData := cat input H A
  have point := drop input O (number input 1)
  have data := join input prefixData (join input Y point)
  apply (byBit input present (cat input (literal input [true]) data) (literal input [false])).output
  intro x
  cases o x <;> rfl

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    {z : X → Fields} {c : X → Coin} {b : X → ℕ} {use : X → Bool} {y : ∀ x, Bits ((z x).w+1)}
    (H : Inputs r u z) (R : Accuracy r u c b)
    (U : Computes r u (fun x => [use x])) (Y : Computes r u (fun x => List.ofFn (y x)))
    {v : ∀ x, Bits (space hf C W P A (z x) (c x) (b x))}
    (V : Computes r u (fun x => List.ofFn (v x)))

include H R U Y V in
theorem uniform :
    Computes r u (fun x => output (post hf C W P A (z x) (c x) (b x) (use x) (y x) (v x))) := by
  let Z := fun x => design hf C W P A (z x) (c x) (b x)
  have S : V19EmitProofLayout.Sizes r u Z := (sizes R hf C W P A H).1
  let a := fun x => workspace (Z x).j (Z x).t (Z x).pad (v x)
  let e := fun x => fields (Z x).j (Z x).t (Z x).pad (v x)
  let l := fun x => mark (Z x) (e x)
  let ret := fun x => if use x then saved (Z x) (e x) else y x
  obtain ⟨G,B⟩ := parts (j := fun x => (Z x).j) (t := fun x => (Z x).t)
    (b := fun x => (Z x).pad) (v := v) H.input S.workspace S.fields V
  have check := test S (v := e) B U
  have L : Computes r u (fun x => List.ofFn (l x).1) := row S (u₀ := e) B
  have O := V19EmitProofDecode.uniform hf C W P A H (h := fun x => (l x).1) (a := a) L G
  have T : Computes r u (fun x => List.ofFn (ret x)) := by
    apply (byBit H.input U (target S (v := e) B) Y).output
    intro x
    dsimp only [ret]
    cases use x <;> rfl
  have reply := readBit (v := a) (i := fun x => (Z x).setup.reply) H.input G S.reply
  have out := payload H.input L reply T O
  apply (iteWord H.input check out (literal H.input [false])).output
  intro x
  exact refused (n := (z x).w)
    (e x = pattern (Z x) (e x) (use x) ∧ (l x).2.1 = some false) _

end
end OwfCommit.V19EmitProofReport
