import OwfCommit.Protocol.HonestImplementation.Spec

/-! A single traversal of the levels suffices for the serialized regular shape, since public node identifiers are not compared. -/
namespace OwfCommit.HonestImplementationRegular

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open ThresholdParameters HonestImplementationLevels HonestImplementationSeeds
open HonestImplementationMaximum (usage maxSender)
open HonestImplementationCalendar (rowBits exchange coins charge line phase)
open HonestImplementationCompute HonestImplementationGrid
open HonestImplementationMeasure (grid repeats measure exchanges)
open PublicHashKey IndexedWireHash
open WordAlgorithmSum (floor)
open NativeHonestTree (NodeSpec Shape)
open HonestImplementationDigits (base mid source_value root_value mid_value source_code root_code mid_code)
open HonestImplementationNode (Node)
open HonestImplementationSpec (pick Spec row)
open HonestImplementationStamp (template)
open WordAlgorithmGather (gather)
open TreeOpeningCodec (unary firstEncode)
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def copies (k : ℕ) (u : Word) : Word := gather fun _ : Fin k => u

theorem copies_len (k : ℕ) (u : Word) : (copies k u).length = k * u.length := by
  simp [copies,WordAlgorithmGather.measure]

def datum (N : NodeSpec) := TreeOpeningCodec.record (HonestImplementationStamp.expected N)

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
    rw [Shape.regular,template,firstEncode,layer,above,copies,← WordAlgorithmGather.vector]
    simp only [ih]
    rfl

theorem root (W : ℕ → NodeSpec × NodeSpec) (b : Bool) (m h : ℕ) (R : NodeSpec × NodeSpec) :
    firstEncode (template b (Shape.thresholdTree m h R W)) = above (pick b R) m (layer W b h) := by
  rw [Shape.thresholdTree,template,firstEncode,above,copies,← WordAlgorithmGather.vector]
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
  WordAlgorithmGather.words input A (w := fun x _ => v x)
    ((WordAlgorithmPair.tail (room input A)).seq (V.restrict (fun i : Range a => i.1)))

theorem code (input : Fits r u) (D : Spec r u N) :
    Computes r u (fun x => datum (N x)) :=
  HonestImplementationStampCode.expectedCode (N := N) input D.input D.output D.hash

theorem makeTop (input : Fits r u) (M : Computes r u (fun x => datum (N x)))
    (A : Computes r u (digits a)) (V : Computes r u v) :
    Computes r u (fun x => above (N x) (a x) (v x)) :=
  cat input (literal input [true]) (cat input
    (cat input M (HonestImplementationNode.count input A)) (multiplication input A V))

end OwfCommit.HonestImplementationRegular
