import V19HonestProofBits

/-! Generate every affine Toeplitz row with zero padding, and the one-bit mask on arbitrary wire lengths. -/
namespace OwfCommit.V19HonestProofToeplitz

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NativeIHSource.seedBit from NativeIHSource

open private OwfCommit.NativeTreeProtocol.nodeHashAt from NativeTreeProtocol

variable {X : Type} {r n m s a : X → ℕ} {u v w : X → Word}
    {seed : ∀ x, Bits (s x)} {y : ∀ x, Bits (m x)}

theorem padded (input : Fits r u) (G : Computes r u (fun x => List.ofFn (seed x)))
    (N : Computes r u (digits n)) :
    Computes r u (fun x => [OwfCommit.NativeIHSource.seedBit (seed x) (n x)]) := by
  have S := width input G
  have yes := take input (drop input G N) (number input 1)
  apply (selectWord input (minus input S N) yes (literal input [false])).output
  intro x
  by_cases lt : n x < s x
  · simp only [show 0 < s x - n x by omega,ite_true,OwfCommit.NativeIHSource.seedBit,lt,dite_true]
    exact at_index (seed x) ⟨n x,lt⟩
  · simp only [show ¬ 0 < s x - n x by omega,ite_false,OwfCommit.NativeIHSource.seedBit,lt,dite_false]

theorem diagonal (input : Fits r u) (G : Computes r u (fun x => List.ofFn (seed x)))
    (M : Computes r u (digits m)) (N : Computes r u (digits n)) :
    Computes r u (fun x => List.ofFn fun j : Fin (m x) =>
      OwfCommit.NativeIHSource.seedBit (seed x) (n x + (m x-1-j.val))) := by
  apply V19RoutineProofTable.bits input M
  have h := room input M
  have A := (V19RoutineProofPair.tail h).seq (G.restrict (fun i : Range m => i.1))
  have last := minus h (lift input M M) (number h 1)
  have j := minus h last (V19CircuitProofTable.index input M)
  exact padded (s := fun i : Range m => s i.1) (seed := fun i => seed i.1) h A (plus h (lift input M N) j)

theorem affine (input : Fits r u) (G : Computes r u (fun x => List.ofFn (seed x)))
    (Y : Computes r u (fun x => List.ofFn (y x))) (A : Computes r u (digits a))
    (i : ∀ x, Fin (a x)) (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => [NativeIHSource.matrixHash (seed x) (y x) (i x)]) := by
  have M := width input Y
  have first := diagonal input G M I
  have last := minus input (plus input M A) (number input 1)
  exact V19RoutineProofBit.xor input (dot input first Y) (padded input G (plus input last I))

theorem matrix (input : Fits r u) (G : Computes r u (fun x => List.ofFn (seed x)))
    (Y : Computes r u (fun x => List.ofFn (y x))) (A : Computes r u (digits a)) :
    Computes r u (fun x => List.ofFn (NativeIHSource.matrixHash (seed x) (y x) : Bits (a x))) := by
  apply V19RoutineProofTable.bits input A
  have h := room input A
  let p := fun i : Range a => i.1
  have orig := V19RoutineProofPair.tail h
  exact affine (seed := fun i => seed i.1) (y := fun i => y i.1) h (orig.seq (G.restrict p))
    (orig.seq (Y.restrict p)) (lift input A A) (fun i => i.2) (V19CircuitProofTable.index input A)

def view (l : Word) : Bits l.length := l.get

theorem asBits (V : Computes r u v) :
    Computes r u (fun x => List.ofFn (view (v x))) :=
  V.output (fun x => (List.ofFn_get (v x)).symm)

theorem node (input : Fits r u) (V : Computes r u v) (W : Computes r u w)
    (A : Computes r u (digits a)) :
    Computes r u (fun x => NativeTreeProtocol.nodeHash (a x) (v x) (w x)) := by
  apply (matrix input (asBits V) (asBits W) A).output
  intro x
  simp [NativeTreeProtocol.nodeHash,OwfCommit.NativeTreeProtocol.nodeHashAt,decodeBits,view]
  rfl

theorem mask (input : Fits r u) (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => [V19Mask.bitHash (v x) (w x)]) := by
  apply (affine input (asBits V) (asBits W) (number input 1) (fun _ => 0) (number input 0)).output
  intro x
  have e := V19Mask.bitHash_encode (view (v x)) (view (w x))
  rw [show List.ofFn (view (v x)) = v x from List.ofFn_get _,
    show List.ofFn (view (w x)) = w x from List.ofFn_get _] at e
  rw [e]
  rfl

end OwfCommit.V19HonestProofToeplitz
