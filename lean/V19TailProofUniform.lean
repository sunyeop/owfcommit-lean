import V19TailProofSpace
import V19TailProofLength
import V19TailProofStep

/-! The dynamic honest suffix has a classical generator at every clock
tick. The output preserves the ordered public rows and the final sender
coordinate, with one explicit flag for failure. -/
namespace OwfCommit.V19TailProofUniform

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

open V19TailProofLoop (State act emit tick run)
open V19TailProof (stage honest)
open V19TailProofSpace (charge)
open V19ResponderProofLoop (Iterate)
open V19RoutineProofMul (times)
open V19RoutineProofGrowth (Poly const)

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

omit hf C W in
theorem seed (input : Fits r u) (Q : Computes r u (fun x => point (q x))) :
    Computes r u (fun x => encode cell (some ([],q x))) :=
  cat input (literal input [true,false]) Q

omit hf C W in
theorem capacity (input : Fits r u) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) (L : Computes r u (digits w))
    (P : Computes r u (digits pos)) :
    Poly r (fun x => charge A (n x) (m x) (w x) (pos x)) := by
  have total := plus input (plus input P L) M
  have obs := (V19SendProofUniform.sizes A input N).2.2.1
  exact size input (plus input (plus input (times input (number input 6) total) (number input 22)) obs)

theorem iterate (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (O : Computes r u (digits offset))
    (M : Computes r u (digits m)) (L : Computes r u (digits w))
    (P : Computes r u (digits pos)) (Q : Computes r u (fun x => point (q x))) :
    Iterate r u (fun x => some ([],q x)) m (fun _ => 3)
      (fun x => tick (stage A (n x) (k x) (valid₀ (n x)) (offset x)) (m x) (w x) (pos x))
      (fun _ => encode cell) where
  count := M
  width := K
  period := number input 3
  seed := seed input Q
  space := by
    have init := size input (V19HonestProofBits.len input (seed input Q))
    have total := init.add ((size input M).mul (capacity A input N M L P))
    refine ⟨_,total,?_⟩
    intro x i h hi _
    exact (V19TailProofSpace.limit (valid₀ (n x)) A (n x) (k x) (offset x)
      (V19PublicTheorem.protocol I.wire f) (m x) (w x) (pos x) (q x) h i hi.le).trans
        (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hi.le))
  step a i y H _ J S :=
    V19TailProofStep.one hf C W A (o := y) H.fit (H.get N) (H.get K) (H.get O)
      (H.get M) (H.get L) (H.get P) J S

omit hf C W in
theorem result (n k offset m w pos : ℕ) (guard : Transcript → Bool)
    (q : Point) (h : List (Bits k)) (eq : h.length = m*3) :
    encode cell ((run (stage A n k guard offset) m w pos (some ([],q))).output h) =
      encode payload ((honest A n k guard offset m w pos q).output h) := by
  let B := stage A n k guard offset
  let a := (run B m w pos (some ([],q))).output h
  change encode cell a = encode payload (V19TailProofLaw.finish m w a)
  cases e : a with
  | none => rfl
  | some z =>
    rcases z with ⟨s,u⟩
    have L := V19TailProofLength.complete B m w pos q h eq e
    simp only [V19TailProofLaw.finish,Option.map_some,encode,payload,cell,
      V19TailProofTape.pack_unpack s L]

theorem serves (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (O : Computes r u (digits offset))
    (M : Computes r u (digits m)) (L : Computes r u (digits w))
    (P : Computes r u (digits pos)) (Q : Computes r u (fun x => point (q x))) :
    Serves r u (fun x => honest A (n x) (k x) (valid₀ (n x)) (offset x)
      (m x) (w x) (pos x) (q x)) (fun x => m x * 3) (fun _ => encode payload) := by
  have H := V19ResponderProofLoop.serves (iterate hf C W A input N K O M L P Q)
  refine ⟨H.command,?_⟩
  intro Y s z a h D E eq
  exact (H.output a h D E eq).output fun i =>
    result A _ _ _ _ _ _ _ _ (h i) (eq i)

end
end OwfCommit.V19TailProofUniform
