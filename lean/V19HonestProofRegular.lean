import V19HonestProofSpec

/-! A single traversal of the levels suffices for the serialized regular shape, since public node identifiers are not compared. -/
namespace OwfCommit.V19HonestProofRegular

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19Parameters V19HonestProofLevels V19HonestProofSeeds
open V19HonestProofMaximum (usage maxSender)
open V19HonestProofCalendar (rowBits exchange coins charge line phase)
open V19HonestProofCompute V19HonestProofGrid
open V19HonestProofMeasure (grid repeats measure exchanges)
open V19PublicKey V19IndexedWireHash
open V19RoutineProofSum (floor)
open NativeHonestTree (NodeSpec Shape)
open V19HonestProofDigits (base mid source_value root_value mid_value source_code root_code mid_code)
open V19HonestProofNode (Node)
open V19HonestProofSpec (pick Spec row)
open V19HonestProofStamp (template)
open V19RoutineProofGather (gather)
open TreeOpeningCodec (unary firstEncode)
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def copies (k : ℕ) (u : Word) : Word := gather fun _ : Fin k => u

theorem copies_len (k : ℕ) (u : Word) : (copies k u).length = k * u.length := by
  simp [copies,V19RoutineProofGather.measure]

def datum (N : NodeSpec) := TreeOpeningCodec.record (V19HonestProofStamp.expected N)

def bottom (N : NodeSpec) := false :: (datum N ++ GraphWire.frame [])
def above (N : NodeSpec) (k : ℕ) (w : Word) :=
  true :: (datum N ++ unary k ++ copies k w)

def layer (W : ℕ → NodeSpec × NodeSpec) (b : Bool) : ℕ → Word
  | 0 => bottom (pick b (W 0))
  | j+1 => above (pick b (W (j+1))) 7 (layer W b j)

theorem regular (W : ℕ → NodeSpec × NodeSpec) (b : Bool) (j s : ℕ) :
    firstEncode (template b (Shape.regular W j s)) = layer W b j := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Shape.regular,template,firstEncode,layer,above,copies,← V19RoutineProofGather.vector]
    simp only [ih]
    rfl

theorem root (W : ℕ → NodeSpec × NodeSpec) (b : Bool) (m h : ℕ) (R : NodeSpec × NodeSpec) :
    firstEncode (template b (Shape.v19 m h R W)) = above (pick b R) m (layer W b h) := by
  rw [Shape.v19,template,firstEncode,above,copies,← V19RoutineProofGather.vector]
  simp only [regular]
  rfl

theorem length_le (W : ℕ → NodeSpec × NodeSpec) (b : Bool) (h c : ℕ)
    (bound : ∀ i : Fin (h+1), (datum (pick b (W i.val))).length ≤ c)
    (j : ℕ) (ok : j ≤ h) :
    (layer W b j).length + (c+10) ≤ 7^j * (2*(c+10)) := by
  induction j with
  | zero =>
    have t : (datum (pick b (W 0))).length ≤ c := bound 0
    rw [layer,bottom,List.length_cons,List.length_append,GraphWire.frame_length,
      List.length_nil,pow_zero]
    omega
  | succ j ih =>
    have t : (datum (pick b (W (j+1)))).length ≤ c := bound ⟨j+1,by omega⟩
    have z := ih (by omega)
    rw [layer,above,List.length_cons,List.length_append,List.length_append,copies_len,
      pow_succ',Nat.mul_assoc,unary,List.length_append,List.length_replicate,List.length_singleton]
    omega

variable {X : Type} {r a : X → ℕ} {u v : X → Word} {N : X → NodeSpec}

theorem multiplication (input : Fits r u) (A : Computes r u (digits a)) (V : Computes r u v) :
    Computes r u (fun x => copies (a x) (v x)) :=
  V19RoutineProofGather.words input A (w := fun x _ => v x)
    ((V19RoutineProofPair.tail (room input A)).seq (V.restrict (fun i : Range a => i.1)))

theorem code (input : Fits r u) (D : Spec r u N) :
    Computes r u (fun x => datum (N x)) :=
  V19HonestProofStampCode.expectedCode (N := N) input D.input D.output D.hash

theorem makeTop (input : Fits r u) (M : Computes r u (fun x => datum (N x)))
    (A : Computes r u (digits a)) (V : Computes r u v) :
    Computes r u (fun x => above (N x) (a x) (v x)) :=
  cat input (literal input [true]) (cat input
    (cat input M (V19HonestProofNode.count input A)) (multiplication input A V))

end OwfCommit.V19HonestProofRegular
