import V19EmitProofReplies
import V19EmitProofSlots

/-! Slice the row header and both measured histories, checking the
challenge and the presence flag before returning the decoded coordinate. -/
namespace OwfCommit.V19EmitProofDecode

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofBit (uniformBits)
open V19RoutineProofRelease (literal)
open V19RoutineProofPredicate (iteWord)
open V19RoutineProofSlice (take drop)
open V19HonestProofBits (len width)
open V19RoutineProofEqual (bits)
open V19CircuitProofPacket (cat)
open V19UniformSender (Program)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19PivotProofView (Fields cap header header_code)
open V19EmitProofNative (Inputs)
open V19EmitProofCodec (coordinate)
open V19EmitProofSlots (sample sample_eq skip challenge first second decode)
open V19EmitProofLayout (Num)
open V19ResponderProofOption (encode)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2300

variable {X : Type} {r m : X → ℕ} {u v : X → Word}

theorem segment (input : Fits r u) (M : Num r u m) (V : Computes r u v) :
    Computes r u (fun x => List.ofFn (sample (m x) (v x))) :=
  (take input (cat input V (uniformBits input M false)) M).output
    (fun _ => (sample_eq _ _).symm)

theorem empty (input : Fits r u) (M : Num r u m) :
    Computes r u (fun x => List.ofFn (fun _ : Fin (m x) => false)) :=
  (uniformBits input M false).output (fun _ => (List.ofFn_const _ false).symm)

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    {z : X → Fields} (H : Inputs r u z)
    {h : ∀ x, Bits (z x).w} {a : ∀ x, Bits (m x)}
    (L : Computes r u (fun x => List.ofFn (h x)))
    (G : Computes r u (fun x => List.ofFn (a x)))

local notation "ok" => (V19Abort.rule I.wire f).valid

include hf C W H L G in
theorem uniform :
    Computes r u (fun x => encode coordinate (decode P A (ok (z x).n) (z x) (h x) (a x))) := by
  let y := fun x => skip (header A (z x)).length (List.ofFn (a x))
  have fit := H.input
  have M := (V19SendProofCode.initial A fit H.security).1
  have K := V19CircuitProofEmit.clock fit H.security A.gates
  have B := header_code A z fit H.security H.offset H.position H.row M K H.transcript H.control
  have Y : Computes r u y :=
    drop fit (drop fit (drop fit G (number fit 1)) (len fit B)) (number fit 3)
  have A₀ := V19RoutineProofPredicate.not fit (bits fit G (empty fit (width fit G)))
  have A₁ := bits fit (segment fit H.row Y) L
  have test := V19RoutineProofPredicate.and fit A₀ A₁
  have tail := drop fit Y H.row
  have V := segment fit K tail
  have S := segment fit K (drop fit tail K)
  have E := V19EmitProofReplies.uniform hf C W P A H L V S
  apply (iteWord fit test E (literal fit [false])).output
  intro x
  dsimp only [decode,challenge,first,second,y]
  split <;> rfl

end
end OwfCommit.V19EmitProofDecode
