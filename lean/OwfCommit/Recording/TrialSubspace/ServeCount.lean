import OwfCommit.Recording.TrialSubspace.Serves
import OwfCommit.Recording.TrialSubspace.Install
import OwfCommit.Recording.RepairOperations.Cap

/-! Read the score from the saved test bits. The comparison at index
zero uses the initialized bit, while the others compare neighbors. -/
namespace OwfCommit.TrialSubspace

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose WordAlgorithmSub
open WordAlgorithmBit (readBit byBit)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open GateArithmeticTable (room index)
open WordAlgorithmLoop (Range)
open HeavySourceEstimate (repetitions)
open RepairOperation (label)
open scoped Classical

noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

private theorem matches_eq (n : ℕ) (b : Bool) (h : Bits n) :
    repetitions n b h =
      ∑ i : Fin n, if (Fin.cons b h : Bits (n+1)) i.castSucc = h i then 1 else 0 := by
  induction n generalizing b with
  | zero => simp [repetitions,HeavySourceEstimate.Alternating.countMatches]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change (if b = h 0 then 1 else 0) + repetitions n (h 0) (Fin.tail h) =
      (if b = h 0 then 1 else 0) + _
    rw [ih, Fin.cons_self_tail]
    apply congrArg (Nat.add (if b = h 0 then 1 else 0))
    apply Finset.sum_congr rfl
    intro i _
    change (if h i.castSucc = h i.succ then 1 else 0) =
      if (Fin.cons b h : Bits (n+2)) i.castSucc.succ = h i.succ then 1 else 0
    rw [Fin.cons_succ]

variable {X : Type} {r n : X → ℕ} {u : X → Word}

theorem repeat_count {h : ∀ x, Bits (n x)} (fit : Fits r u)
    (N : Computes r u (digits n)) (H : Computes r u (fun x => List.ofFn (h x))) :
    Computes r u (digits fun x => repetitions (n x) true (h x)) := by
  let f := fun x (i : Fin (n x)) =>
    if (Fin.cons true (h x) : Bits (n x + 1)) i.castSucc = h x i then 1 else 0
  refine numEq (WordAlgorithmSum.sum (f := f) fit N ?_)
    (fun x => (matches_eq (n x) true (h x)).symm)
  have fit₁ := room fit N
  have I := index fit N
  let a := fun i : Range n => i.1
  have H₁ := (WordAlgorithmPair.tail fit₁).seq (H.restrict a)
  have last : Computes _ _ (fun i : Range n =>
      List.ofFn (Fin.cons true (h (a i)) : Bits (n (a i)+1))) :=
    (cat fit₁ (literal fit₁ [true]) H₁).output (fun _ => (List.ofFn_cons _ _).symm)
  have A := readBit (v := fun i => h (a i)) (i := fun i => i.2) fit₁ H₁ I
  have B := readBit (v := fun i => (Fin.cons true (h (a i)) : Bits (n (a i)+1)))
    (i := fun i => i.2.castSucc) fit₁ last I
  apply (byBit fit₁ (WordAlgorithmBit.xor fit₁ B A) (number fit₁ 0) (number fit₁ 1)).output
  intro i
  dsimp only [digits,f,a]
  cases (Fin.cons true (h i.1) : Bits (n i.1 + 1)) i.2.castSucc <;> cases h i.1 i.2 <;> rfl

theorem count_label {h : ∀ x, Bits (2*(n x+1))} (fit : Fits r u)
    (N : Computes r u (digits n)) (H : Computes r u (fun x => List.ofFn (h x))) :
    Computes r u (fun x => label (count (n x) (h x))) :=
  cat fit (literal fit [true])
    (repeat_count fit (times fit (number fit 2) (plus fit N (number fit 1))) H)

theorem alternate_time (fit : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => ticks 3 (n x)) :=
  numEq (times fit N (number fit 3)) (fun _ => (ticks_eq _ _).symm)

theorem scored_time (fit : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => scoredTicks 3 (n x)) :=
  let m := plus fit N (number fit 1)
  plus fit (alternate_time fit (times fit (number fit 2) m)) (clean_time fit m)

theorem estimate_time (fit : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => estimateTicks (n x)) :=
  plus fit (number fit 1) (plus fit (scored_time fit N) (number fit 6))

theorem planned_time (fit : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => 12*(n x+1)+7) :=
  numEq (estimate_time fit N) (fun _ => estimateTicks_eq _)

end
end OwfCommit.TrialSubspace
