import OwfCommit.Machines.WordAlgorithms.Predicate

/-! Complete equality testing of two computed words, with different lengths handled before comparing bits. -/
namespace OwfCommit.WordAlgorithmEqual

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u v w : X → Word}

theorem xor_zero {m : ℕ} (f g : Bits m) :
    (∑ i, (Bool.xor (f i) (g i)).toNat) = 0 ↔ f = g := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro e
    funext i
    have a := e i (Finset.mem_univ i)
    cases h : f i <;> cases k : g i <;> simp_all
  · rintro rfl i _
    cases f i <;> rfl

theorem bits {f g : ∀ x, Bits (n x)} (input : Fits r u)
    (F : Computes r u (fun x => List.ofFn (f x)))
    (G : Computes r u (fun x => List.ofFn (g x))) :
    Checks r u (fun x => f x = g x) := by
  have N := width input F
  let p := fun i : Range n => i.1
  have h := room input N
  have J := GateArithmeticTable.index input N
  have orig := WordAlgorithmPair.tail h
  have left := readBit (v := fun i => f (p i)) (i := fun i => i.2) h (orig.seq (F.restrict p)) J
  have right := readBit (v := fun i => g (p i)) (i := fun i => i.2) h (orig.seq (G.restrict p)) J
  have count := WordAlgorithmSum.sum input N (f := fun x i => (Bool.xor (f x i) (g x i)).toNat)
    (toCount (WordAlgorithmBit.xor h left right))
  exact transfer (natEq input count (number input 0)) (fun _ => xor_zero _ _)

theorem words (input : Fits r u) (V : Computes r u v) (W : Computes r u w) :
    Checks r u (fun x => v x = w x) := by
  have matchLen := natEq input (len input V) (len input W)
  apply branch input matchLen
  · let Y := {x : X // (v x).length = (w x).length}
    let p : Y → X := Subtype.val
    let f := fun i : Y => sized (v (p i)) (show (v (p i)).length = (v (p i)).length from rfl)
    let g := fun i : Y => sized (w (p i)) i.property.symm
    have fv (i : Y) : List.ofFn (f i) = v (p i) := of_sized ..
    have gw (i : Y) : List.ofFn (g i) = w (p i) := of_sized ..
    have A := bits (f := f) (g := g) (Poly.restrict input p)
      ((V.restrict p).output (fun i => (fv i).symm)) ((W.restrict p).output (fun i => (gw i).symm))
    have ok (i : Y) : f i = g i ↔ v (p i) = w (p i) := by
      rw [← List.ofFn_injective.eq_iff,fv,gw]
    exact transfer A ok
  · let p := Subtype.val (p := fun x => ¬ (v x).length = (w x).length)
    apply (literal (Poly.restrict input p) [false]).output
    intro i
    have h : v (p i) ≠ w (p i) := fun e => i.property (congrArg List.length e)
    simp [h,p]

end OwfCommit.WordAlgorithmEqual
