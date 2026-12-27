import OwfCommit.Strings.Issue
import OwfCommit.Strings.LoopBound

/-! Encode the public prefix and private control, then compile the receiver's
reply to a measured sender call. Only the local row enters the receiver. -/
namespace OwfCommit.StringCommitment

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSlice (joinWords join joinedLen)
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History concat singleton)
open ProverInitializationScript (Script)
open ProverInitializationTape (Tape)
open ProverInitializationRepeat (Clocked Info)
open ProverInitializationCoins (fair)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400

variable {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}
    {X : Type} {r n l : X → ℕ} {u : X → Word} {x : X → Row}
    {h : ∀ i, ProverInitializationScript.History (space P A (n i))}

theorem unsave (F : Fits r u) (V : Computes r u (fun i => save (x i))) :
    History r u (fun i => (x i).1) ∧ Computes r u (fun i => (x i).2) := by
  have B := WordAlgorithmSlice.split (u := fun i => record (x i).1)
    (v := fun i => (x i).2) (fits_of_computes V F)
  exact ⟨V.seq B.1,V.seq B.2⟩

variable {s : X → Transcript} {z : ∀ i, Bits (P.receiverCoins (n i))}

theorem turn_info (ok : Public P) (a : Uniform A) {j : X → ℕ}
    (F : Fits r u) (N : Computes r u (digits n)) (S : History r u s)
    (Z : Computes r u (fun i => List.ofFn (z i))) (V : Computes r u (fun i => save (x i)))
    (H : Tape r u h) :
    Info r u (fun _ => save) (fun i => turn P A (n i) (s i) (z i) (j i) (x i)) h := by
  have T := unsave (x := x) F V
  have Q : Request r u n (fun i => s i ++ (x i).1) (fun i => (x i).2) :=
    ⟨F,N,concat F S T.1,T.2⟩
  have O := issue_info (P := P) a Q H
  let p := fun i => (issue P A (n i) (s i ++ (x i).1) (x i).2).value (h i)
  have B := WordAlgorithmSlice.split (u := fun i => (p i).1)
    (v := fun i => (p i).2) (fits_of_computes O.value F)
  have M := O.value.seq B.1
  have W := ok.reply (s := z) F N T.1 M Z
  exact ⟨O.gates,join F (concat F T.1 (singleton F M W)) (O.value.seq B.2)⟩

theorem LoopBound.cost_poly (a : Uniform A) (F : Fits r u)
    (N : Computes r u (digits n)) (C k : ℕ) :
    Poly r (fun i => LoopBound.rise (A.cap (n i)) (C*(n i+1)^k)) :=
  LoopBound.rise_poly (size F (a.cap.get F N)) ((const r C).mul (((size F N).add (const r 1)).pow k))

theorem rounds_info (ok : Public P) (a : Uniform A)
    (F : Fits r u) (N : Computes r u (digits n)) (L : Computes r u (digits l))
    (S : History r u s) (Z : Computes r u (fun i => List.ofFn (z i)))
    (V : Computes r u (fun i => save (x i))) (H : Tape r u h) :
    Info r u (fun _ => save) (fun i => rounds P A (n i) (s i) (z i) (x i) (l i)) h := by
  apply Clocked.read (m := fun _ => 1) (a := l) (e := fun _ => save)
    (f := fun i => turn P A (n i) (s i) (z i)) (z := x) _ F H
  refine ⟨number F 1,L,V,?_,?_⟩
  · obtain ⟨C,k,B⟩ := ok.bounded
    have K := LoopBound.cost_poly a F N C k
    refine ⟨_,(fits_of_computes V F).add ((size F L).mul K),?_⟩
    intro i j lt t
    exact (LoopBound.rounds_bound a (B (n i)) (s i) (z i) (x i) j t).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ lt.le) _)
  · intro Y p v j y t D U _ _ R T
    exact turn_info ok a (j := j) (s := fun i => s (p i)) (z := fun i => z (p i)) (x := y) D
      (U.seq (N.restrict p)) (U.seq (S.restrict p)) (U.seq (Z.restrict p)) R T

end
end OwfCommit.StringCommitment
