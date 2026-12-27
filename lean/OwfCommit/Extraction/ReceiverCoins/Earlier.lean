import OwfCommit.Extraction.ReceiverCoins.Widths
import OwfCommit.Extraction.ReceiverCoins.Row

/-! Uniformly prepare all earlier receiver tapes for a source call.
The selected branch is fixed true. Both parts of the selected tree
and all strictly later copies are zero. -/
namespace OwfCommit.SourceCoinsEarlier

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

open FreshParent (EarlierCases blankParents)
open SourceCoinsRow (earlier unpack row full own tree)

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

def width := i.val * (ProtocolGrid.schedule I.wire f).copies.receiverWidth n

def z : Bits (width I f n i) ≃ EarlierCases I.wire f n i := earlier i (w)

def tape (u : Bits (width I f n i)) : Tape A n :=
  FreshParent.tape I.wire f n normal i (fun _ => false,z I f n i u)
    (blankParents I.wire f n normal i)

theorem law :
    (PMF.uniformOfFintype (Bits (width I f n i))).map (tape I f n normal i) =
      (PMF.uniformOfFintype (EarlierCases I.wire f n i)).map (fun coins =>
        FreshParent.tape I.wire f n normal i (fun _ => false,coins)
          (blankParents I.wire f n normal i)) := by
  rw [← PermutationDecoder.map_uniform (z I f n i),PMF.map_comp]
  rfl

theorem layout (u : Bits (width I f n i)) :
    List.ofFn (tape I f n normal i u) =
      List.ofFn u ++ ((List.replicate (k) false ++
        ([true] ++ List.replicate (r) false)) ++ List.replicate (l) false) := by
  let sub := FreshParent.sourceWidth_le I.wire f n normal i
  let p := (FreshParent.layout I.wire f n normal i).symm ((fun _ => false,z I f n i u),
    blankParents I.wire f n normal i)
  let F := blankFuture A n i (a)
  let fit := firstWidth_le I.wire f n normal i
  let x := join A n i fit true p F
  let later : Bits (l) := fun _ => false
  have early (j : Earlier A n i) : row x j.1 = earlier i (w) u j :=
    join_early A n i fit true p F j
  have late (j : Later A n i) : row x j.1 = unpack i (w) later j :=
    join_late A n i fit true p F j
  refine Eq.trans (full x i u later early late) ?_
  have blank : p.1 = fun _ => false := by
    apply (splitTree sub).injective
    exact (splitTree sub).apply_symm_apply (fun _ => false, fun _ => false)
  have middle := own A n i fit true p F
  change List.ofFn (row x i) = _ at middle
  rw [middle,blank]
  have split : List.replicate (a) false ++ List.replicate ((r)-(a)) false =
      List.replicate (r) false := by
    rw [← List.replicate_add,Nat.add_sub_of_le fit]
  simp only [F,blankFuture,later,List.ofFn_const,split]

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
    Computes r u (digits fun x => width I f (n x) (i x)) :=
  times input J (build f C W input N).recvWidth

include C W in
theorem emit {z : ∀ x, Bits (width I f (n x) (i x))}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => List.ofFn (tape I f (n x) (normal x) (i x) (z x))) := by
  have D := build f C W input N
  have K := SourceCoinsWidths.key (f := f) C input N
  have L := times input (minus input D.count (plus input J (number input 1))) D.recvWidth
  have B := cat input (literal input [true]) (uniformBits input D.receiver false)
  have Q := cat input (uniformBits input K false) B
  exact (cat input Z (cat input Q (uniformBits input L false))).output
    (fun x => (layout I f (n x) (normal x) (i x) (z x)).symm)

end
end OwfCommit.SourceCoinsEarlier
