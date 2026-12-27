import OwfCommit.Binding.UnreadCoins
import OwfCommit.Protocol.HonestImplementation.Split

/-! Exact receiver-tape blocks in public copy order. Earlier copies can
be blanked while preserving an independent packed suffix. -/
namespace OwfCommit.SourceCoinsRow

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

variable {c w : ℕ}

def row (x : Bits (c*w)) (j : Fin c) : Bits w := fun b => x (finProdFinEquiv (j,b))

def later (i : Fin c) : Fin (c-(i.val+1)) ≃ {j : Fin c // i < j} where
  toFun a := ⟨⟨i.val+1+a.val,by omega⟩,by change i.val < i.val+1+a.val; omega⟩
  invFun j := ⟨j.val.val-(i.val+1),by have := j.property; omega⟩
  left_inv a := by apply Fin.ext; simp
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have h := j.property
    exact Nat.add_sub_of_le (Nat.succ_le_of_lt h)

def before (i : Fin c) : Fin i.val ≃ {j : Fin c // j < i} where
  toFun a := ⟨⟨a.val,a.isLt.trans i.isLt⟩,a.isLt⟩
  invFun j := ⟨j.val.val,j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def arrange {α : Type} {m : ℕ} (e : Fin m ≃ α) (w : ℕ) :
    Bits (m*w) ≃ (α → Bits w) where
  toFun z j := row z (e.symm j)
  invFun f b := f (e (finProdFinEquiv.symm b).1) (finProdFinEquiv.symm b).2
  left_inv z := by
    funext b
    simp only [row,Equiv.symm_apply_apply]
    exact congrArg z (finProdFinEquiv.apply_symm_apply b)
  right_inv f := by
    funext j b
    simp [row]

def earlier (i : Fin c) (w : ℕ) := arrange (before i) w
def unpack (i : Fin c) (w : ℕ) := arrange (later i) w

theorem read_at (x : Bits (c*w)) (j : Fin (c*w)) (a : Fin c) (b : Fin w)
    (eq : j.val = b.val + w*a.val) : x j = row x a b := congrArg x (Fin.ext eq)

theorem full (x : Bits (c*w)) (i : Fin c) (p : Bits (i.val*w)) (y : Bits ((c-(i.val+1))*w))
    (early : ∀ j : {j : Fin c // j < i}, row x j.1 = earlier i w p j)
    (late : ∀ j : {j : Fin c // i < j}, row x j.1 = unpack i w y j) :
    List.ofFn x = List.ofFn p ++ (List.ofFn (row x i) ++ List.ofFn y) := by
  have tot : c*w = i.val*w + (w+(c-(i.val+1))*w) := by
    have a : c = i.val + 1 + (c-(i.val+1)) := (Nat.add_sub_of_le i.isLt).symm
    calc
      _ = (i.val+1+(c-(i.val+1)))*w := congrArg (· * w) a
      _ = _ := by ring
  apply List.ext_getElem
  · simp only [List.length_append,List.length_ofFn,tot]
  intro j h h'
  rw [List.getElem_ofFn]
  have bound : j < c*w := by simpa using h
  by_cases prev : j < i.val*w
  · rw [List.getElem_append_left (by simpa using prev),List.getElem_ofFn]
    obtain ⟨⟨a,b⟩,eq⟩ := finProdFinEquiv.surjective (⟨j,prev⟩ : Fin (i.val*w))
    rw [read_at x _ (before i a).val b (congrArg Fin.val eq.symm),early]
    exact congrArg p eq
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt prev)]
  by_cases here : j-i.val*w < w
  · rw [List.getElem_append_left (by simpa using here),List.getElem_ofFn]
    exact read_at x _ i _ (by simp only [List.length_ofFn,Nat.mul_comm w i.val]; omega)
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt here),List.getElem_ofFn]
  obtain ⟨⟨a,b⟩,eq⟩ := finProdFinEquiv.surjective
    (⟨j-i.val*w-w,by omega⟩ : Fin ((c-(i.val+1))*w))
  have e : b.val+w*a.val = j-i.val*w-w := congrArg Fin.val eq
  rw [read_at x _ (later i a).val b (by
    change j = b.val+w*(i.val+1+a.val)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm w i.val]
    omega),late]
  change row y ((later i).symm (later i a)) b = _
  rw [Equiv.symm_apply_apply]
  exact congrArg y (eq.trans (Fin.ext (by simp only [List.length_ofFn])))

theorem packed (x : Bits (c*w)) (i : Fin c) (y : Bits ((c-(i.val+1))*w))
    (early : ∀ j : Fin c, j < i → row x j = fun _ => false)
    (late : ∀ j : {j : Fin c // i < j}, row x j.1 = unpack i w y j) :
    List.ofFn x = List.replicate (w*i.val) false ++ (List.ofFn (row x i) ++ List.ofFn y) := by
  refine Eq.trans (full x i (fun _ => false) y (fun j => early j.1 j.2) late) ?_
  rw [List.ofFn_const,Nat.mul_comm i.val]

theorem parts {a b : ℕ} (x : Bits (a+b)) :
    List.ofFn x = List.ofFn (splitTape a b x).1 ++ List.ofFn (splitTape a b x).2 := by
  rw [← HonestImplementationSplit.left_eq,← HonestImplementationSplit.right_eq,List.take_append_drop]

theorem tree {a b : ℕ} (fit : a ≤ b) (x : Bits b) :
    List.ofFn x = List.ofFn (splitTree fit x).1 ++ List.ofFn (splitTree fit x).2 := by
  let z : Bits (a+(b-a)) := x ∘ Fin.cast (Nat.add_sub_of_le fit)
  refine Eq.trans ?_ (parts z)
  apply List.ext_getElem
  · simp [Nat.add_sub_of_le fit]
  intro j h g
  rw [List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem own (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n)) {k : ℕ}
    (fit : k ≤ A.treeReceiver n) (b : Bool) (p : Past A n i k) (f : Future A n i k) :
    List.ofFn (A.copies.receiverTape n (join A n i fit b p f) i) =
      List.ofFn f.1.1 ++ ([b] ++ (List.ofFn p.1 ++ List.ofFn f.1.2)) := by
  let v := A.copies.receiverTape n (join A n i fit b p f) i
  obtain ⟨key,branch,rest⟩ := join_selected A n i fit b p f
  have q : List.ofFn v = List.ofFn ((A.setup n).key v) ++
      ([(A.setup n).branch v] ++ List.ofFn ((A.setup n).receiverTreeTape v)) := by
    refine (parts (a := (A.setup n).keyWidth) (b := 1+A.treeReceiver n) v).trans ?_
    apply congrArg (List.append _)
    rw [parts (a := 1),List.ofFn_succ,List.ofFn_zero]
    rfl
  dsimp only [v] at q
  rw [q,tree fit,rest,key,branch]

end
end OwfCommit.SourceCoinsRow
