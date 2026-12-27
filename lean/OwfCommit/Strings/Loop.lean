import OwfCommit.Strings.LoopTurn

/-! The outer loop draws one fresh receiver tape per session. Both loops
are compiled by the counted-loop routine with the generated public sizes. -/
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

theorem session_info (ok : Public P) (a : Uniform A) {j : X → ℕ}
    (F : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u (fun i => save (x i))) (H : Tape r u h) :
    Info r u (fun _ => save) (fun i => session P A (n i) (j i) (x i)) h := by
  have T := unsave (x := x) F V
  have one := number F 1
  have W := a.width.get F N
  have E := ok.coins.get F N
  have G := ProverInitializationAccess.tape F W E H
  let z := fun i => (fair (A.width (n i)) (space P A (n i))
    (P.receiverCoins (n i))).value ((h i).take 1)
  have Z := (ProverInitializationAccess.tape F W E (H.first F one)).value
  have R := rounds_info ok a (x := fun i => ([],(x i).2)) (z := z)
    F N (ok.rounds.get F N) T.1 Z
    (join F (WordAlgorithmHistory.empty F) T.2) (H.rest F one)
  let y := fun i => (rounds P A (n i) (x i).1 (z i) ([],(x i).2)
    (P.rounds (n i))).value ((h i).drop 1)
  have Y := unsave (x := y) F R.value
  unfold session
  apply ProverInitializationBind.bind F one H G
  exact ⟨R.gates,join F (concat F T.1 Y.1) Y.2⟩

theorem many_info (ok : Public P) (a : Uniform A)
    (F : Fits r u) (N : Computes r u (digits n)) (L : Computes r u (digits l))
    (V : Computes r u (fun i => save (x i))) (H : Tape r u h) :
    Info r u (fun _ => save) (fun i => many P A (n i) (x i) (l i)) h := by
  have D := ok.rounds.get F N
  apply Clocked.read (m := fun i => sessionSteps P (n i)) (a := l) (e := fun _ => save)
    (f := fun i => session P A (n i)) (z := x) _ F H
  refine ⟨plus F (number F 1) D,L,V,?_,?_⟩
  · obtain ⟨C,k,B⟩ := ok.bounded
    have K := (size F D).mul (LoopBound.cost_poly a F N C k)
    refine ⟨_,(fits_of_computes V F).add ((size F L).mul K),?_⟩
    intro i j lt t
    have E := LoopBound.replay (sessionSteps P (n i)) (session P A (n i)) (x i) t j _
      (LoopBound.session_bound a (B (n i)))
    exact E.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ lt.le) _)
  · intro Y p v j y t D U _ _ R T
    exact session_info ok a (j := j) (x := y) D (U.seq (N.restrict p)) R T

end
end OwfCommit.StringCommitment
