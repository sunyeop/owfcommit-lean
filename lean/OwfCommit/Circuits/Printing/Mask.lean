import OwfCommit.Circuits.Printing.FullReadout

/-!
# Implementing a bounded reader with a separate measurement tape

A classical polynomial-time preprocessor may replace the suffix with
zeroes when the public word fills the port. This realizes every original
window game exactly in the full-read model using the very same gates.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open ArgumentReduction RelationExecution
open AdaptiveSender (Input limit_computes)
open CircuitDefer (Queries blank)
open CircuitFeedforward (poly_iff)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmJoin (digits)
open WordAlgorithmSlice (drop)
open WordAlgorithmBit (uniformBits)
open WordAlgorithmPredicate (natLt iteWord)
open HonestImplementationBits (len)
open GateArithmeticPacket (cat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3200

namespace Box
variable {q : ℕ → ℕ} (B : Box q)

private theorem mask_readable :
    Readable B.circuit Input.n word (fun x : B.Domain => q x.n) B.answer := by
  let p := fun i : Queries B.extra => i.1
  let j := fun i : Queries B.extra => i.1.n
  let a (i : Queries B.extra) : Queries B.extra :=
    ⟨i.1, if i.1.w.length < B.window i.1.n then i.2 else blank _⟩
  have I := frame_ok B.coefficient B.degree
  have M := WordAlgorithmJoin.size I.fits B.extra_code
  have A := appended_fit I.fits M
  have R := I.read B.extra M
  have W := R.seq ((word_w _ _).restrict p)
  have L := R.seq ((WordAlgorithmLength.length I.fits).restrict p)
  have H : Computes j (appended word B.extra) (fun i => List.ofFn i.2) :=
    (drop A (identity _ _) L).output (fun _ => List.drop_left)
  have E := R.seq (B.extra_code.restrict p)
  have N := R.seq ((word_n _ _).restrict p)
  have K := N.seq ((limit_computes B.coefficient B.degree).restrict j)
  have S : Computes j (appended word B.extra) (fun i => List.ofFn (a i).2) := by
    apply (iteWord A (natLt A (len A W) K) H (uniformBits A E false)).output
    intro i
    dsimp only [a]
    unfold window
    split
    · rfl
    · exact (List.ofFn_const _ false).symm
  have O : Computes j (appended word B.extra) (fun i => B.out i.1 i.2) :=
    (poly_iff A).mp B.reader
  exact (poly_iff A).mpr ((cat A R S).seq (O.restrict a))

def mask : Box q := { B with out := B.answer, reader := B.mask_readable }

theorem mask_fullMove (x : B.Domain) : B.mask.fullMove x = B.move x := rfl
theorem mask_fullTwo (x : B.Domain) : B.mask.fullTwo x = B.two x := rfl
theorem mask_forget (x : B.Domain) : B.mask.forget x = B.forget x := rfl

end Box

def FixedBit.mask (A : FixedBit) : FixedBit := ⟨A.first,A.later.mask⟩

theorem FixedBit.mask_full (A : FixedBit) : A.mask.full = A.game := rfl

variable {R : Relation}

def Station.mask (A : Station R) : Station R := ⟨A.first,A.only,A.later.mask⟩

theorem Station.mask_full (A : Station R) : A.mask.full = A.strategy := rfl

end
end OwfCommit.PrintedCircuit.Static.Window
