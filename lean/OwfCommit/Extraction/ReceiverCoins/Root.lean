import OwfCommit.Extraction.ReceiverCoins.Widths
import OwfCommit.Extraction.ReceiverCoins.Row

/-! The root draw uses one fair branch bit, an independent key, a
second-phase tree suffix, and complete tapes for strictly later copies. -/
namespace OwfCommit.SourceCoinsRoot

open TwoPhaseCommitment SharedCommitment NativeSenderOpening
open PublicHashKey (Index)
open KeyInjection (Tape)
open UnreadCoins (Earlier Later Past Future splitTree join join_selected join_early join_late
  blankFuture firstWidth firstWidth_le)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

open GuessEffect (FreshCoins receiverTape)
open SourceCoinsRow (unpack row packed own)

def bit : Bits 1 ≃ Bool where
  toFun z := z 0
  invFun b := fun _ => b
  left_inv z := by funext j; rw [Subsingleton.elim j 0]
  right_inv _ := rfl

attribute [local irreducible] ProtocolGrid.schedule

section Physical
variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (n : ℕ)
local notation "A" => ProtocolGrid.schedule I.wire f
variable (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))

local notation "m" => (A).copies.count n
local notation "w" => (A).copies.receiverWidth n
local notation "r" => (A).treeReceiver n
local notation "k" => ((A).setup n).keyWidth
local notation "a" => firstWidth I.wire f n normal i
local notation "l" => ((m)-(i.val+1))*(w)

def width := 1 + ((((A).setup n).keyWidth +
    ((A).treeReceiver n - firstWidth I.wire f n normal i)) +
    ((A).copies.count n - (i.val+1)) * (A).copies.receiverWidth n)

def z : Bits (width I f n normal i) ≃ FreshCoins I f n normal i :=
  (splitTape 1 _).trans (Equiv.prodCongr bit
    ((splitTape ((k)+((r)-(a))) (l)).trans
      (Equiv.prodCongr (splitTape (k) _) (unpack i (w)))))

def tape (u : Bits (width I f n normal i)) : Tape A n :=
  receiverTape I f n normal i (z I f n normal i u)

theorem law :
    (PMF.uniformOfFintype (Bits (width I f n normal i))).map (tape I f n normal i) =
      (PMF.uniformOfFintype (FreshCoins I f n normal i)).map (receiverTape I f n normal i) := by
  rw [← PermutationDecoder.map_uniform (z I f n normal i),PMF.map_comp]
  rfl

theorem layout (b : Bool) (key : Bits (k)) (tree : Bits ((r)-(a))) (later : Bits (l)) :
    List.ofFn (receiverTape I f n normal i (b,(key,tree),unpack i (w) later)) =
      List.replicate ((w)*i.val) false ++
        ((List.ofFn key ++ ([b] ++ (List.replicate (a) false ++ List.ofFn tree))) ++
          List.ofFn later) := by
  let p := ResampledTrial.blankPast I f n i normal
  let F : Future A n i (a) := ((key,tree),unpack i (w) later)
  let fit := firstWidth_le I.wire f n normal i
  let x := join A n i fit b p F
  have early (j : Fin (m)) (lt : j < i) : row x j = fun _ => false :=
    join_early A n i fit b p F ⟨j,lt⟩
  have late (j : Later A n i) : row x j.1 = unpack i (w) later j :=
    join_late A n i fit b p F j
  refine Eq.trans (packed x i later early late) ?_
  have middle : List.ofFn (row x i) = List.ofFn key ++
      ([b] ++ (List.replicate (a) false ++ List.ofFn tree)) := by
    refine Eq.trans (own A n i fit b p F) ?_
    change List.ofFn key ++ ([b] ++ (List.ofFn (fun _ : Fin (a) => false) ++ List.ofFn tree)) = _
    rw [List.ofFn_const]
  rw [middle]

end Physical

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open WordAlgorithmSum (numEq logTwo)
open GateArithmeticPacket (cat)
open HonestImplementationPrograms (build)


variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u : X → Word} (C : Code I) (W : WidthCode d)
local notation "A" => ProtocolGrid.schedule I.wire f
variable {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}

include C W in
theorem size (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => width I f (n x) (normal x) (i x)) := by
  have D := build f C W input N
  have K := SourceCoinsWidths.key (f := f) C input N
  have A₁ := SourceCoinsWidths.stage (f := f) (normal := normal) (i := i) C W input N
  have L := times input (minus input D.count (plus input J (number input 1))) D.recvWidth
  exact plus input (number input 1) (plus input (plus input K (minus input D.receiver A₁)) L)

include C W in
theorem emit {z : ∀ x, Bits (width I f (n x) (normal x) (i x))}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => List.ofFn (tape I f (n x) (normal x) (i x) (z x))) := by
  have D := build f C W input N
  have K := SourceCoinsWidths.key (f := f) C input N
  have A₁ := SourceCoinsWidths.stage (f := f) (normal := normal) (i := i) C W input N
  let k := fun x => ((A).setup (n x)).keyWidth
  let a := fun x => (A).treeReceiver (n x) - firstWidth I.wire f (n x) (normal x) (i x)
  let l := fun x => ((A).copies.count (n x)-((i x).val+1))*(A).copies.receiverWidth (n x)
  let p := fun x => splitTape 1 (k x+a x+l x) (z x)
  let q := fun x => splitTape (k x+a x) (l x) (p x).2
  let s := fun x => splitTape (k x) (a x) (q x).1
  obtain ⟨B,U⟩ := HonestImplementationSplit.split (b := fun x => k x+a x+l x) (v := z)
    input (number input 1) Z
  obtain ⟨Y,L⟩ := HonestImplementationSplit.split (b := l) (v := fun x => (p x).2)
    input (plus input K (minus input D.receiver A₁)) U
  obtain ⟨V,T⟩ := HonestImplementationSplit.split (b := a) (v := fun x => (q x).1) input K Y
  have E := uniformBits input (times input D.recvWidth J) false
  have Q := cat input V (cat input B (cat input (uniformBits input A₁ false) T))
  apply (cat input E (cat input Q L)).output
  intro x
  have e : List.ofFn (p x).1 = [(p x).1 0] := by rw [List.ofFn_succ,List.ofFn_zero]
  refine Eq.trans ?_ (layout I f (n x) (normal x) (i x) ((p x).1 0) (s x).1 (s x).2 (q x).2).symm
  simp only [p] at e
  rw [e]

end
end OwfCommit.SourceCoinsRoot
