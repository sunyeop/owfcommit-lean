import OwfCommit.Extraction.ReceiverCoins.Widths
import OwfCommit.Extraction.ReceiverCoins.Row

/-! Fill the parent portion of the selected first-phase table with fresh
fair bits. The selected branch is true and all other coordinates are zero. -/
namespace OwfCommit.SourceCoinsSource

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

open FreshParent (parentTapeLaw sourceWidth sourceWidth_le blankLeaves)
open SourceCoinsRow (unpack row packed own tree)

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
local notation "s" => sourceWidth I.wire f n normal i
local notation "l" => ((m)-(i.val+1))*(w)

def width := firstWidth I.wire f n normal i - sourceWidth I.wire f n normal i

def tape (u : Bits (width I f n normal i)) : Tape A n :=
  FreshParent.tape I.wire f n normal i (blankLeaves I.wire f n normal i) u

theorem law :
    (PMF.uniformOfFintype (Bits (width I f n normal i))).map (tape I f n normal i) =
      parentTapeLaw I f n normal i := rfl

theorem layout (u : Bits (width I f n normal i)) :
    List.ofFn (tape I f n normal i u) =
      List.replicate ((w)*i.val) false ++
        ((List.replicate (k) false ++ ([true] ++
          ((List.replicate (s) false ++ List.ofFn u) ++ List.replicate ((r)-(a)) false))) ++
          List.replicate (l) false) := by
  let sub := sourceWidth_le I.wire f n normal i
  let p := (FreshParent.layout I.wire f n normal i).symm (blankLeaves I.wire f n normal i,u)
  let F := blankFuture A n i (a)
  let fit := firstWidth_le I.wire f n normal i
  let x := join A n i fit true p F
  let later : Bits (l) := fun _ => false
  have early (j : Fin (m)) (lt : j < i) : row x j = fun _ => false :=
    join_early A n i fit true p F ⟨j,lt⟩
  have late (j : Later A n i) : row x j.1 = unpack i (w) later j :=
    join_late A n i fit true p F j
  refine Eq.trans (packed x i later early late) ?_
  have parent : List.ofFn p.1 = List.replicate (s) false ++ List.ofFn u := by
    have eq : splitTree sub p.1 = (fun _ => false,u) := (splitTree sub).apply_symm_apply _
    rw [tree sub p.1,eq]
    simp only [List.ofFn_const]
  have middle := own A n i fit true p F
  change List.ofFn (row x i) = _ at middle
  rw [middle,parent]
  simp only [F,blankFuture,later,List.ofFn_const]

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
    (_J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => width I f (n x) (normal x) (i x)) :=
  minus input (SourceCoinsWidths.stage (f := f) (normal := normal) (i := i) C W input N)
    (SourceCoinsWidths.leaves (f := f) (normal := normal) (i := i) C W input N)

include C W in
theorem emit {z : ∀ x, Bits (width I f (n x) (normal x) (i x))}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => List.ofFn (tape I f (n x) (normal x) (i x) (z x))) := by
  have D := build f C W input N
  have K := SourceCoinsWidths.key (f := f) C input N
  have A₁ := SourceCoinsWidths.stage (f := f) (normal := normal) (i := i) C W input N
  have S := SourceCoinsWidths.leaves (f := f) (normal := normal) (i := i) C W input N
  have E := uniformBits input (times input D.recvWidth J) false
  have L := times input (minus input D.count (plus input J (number input 1))) D.recvWidth
  have T := cat input (cat input (uniformBits input S false) Z)
    (uniformBits input (minus input D.receiver A₁) false)
  have Q := cat input (uniformBits input K false) (cat input (literal input [true]) T)
  exact (cat input E (cat input Q (uniformBits input L false))).output
    (fun x => (layout I f (n x) (normal x) (i x) (z x)).symm)

end
end OwfCommit.SourceCoinsSource
