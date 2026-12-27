import OwfCommit.Simulation.RoundSchedule.Close

/-! Induction over replies and over edges. Saving a completed transcript takes
one idle slot. An early abort retains the previous commits and the incoming
sender message when constructing the final abort query. -/
namespace OwfCommit.RoundScheduleEdges

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptivePath AdaptiveVerifierProgram AdaptiveVerifierTree
open AdaptiveVerifierQuery (Phase Query)
open InputSizedVerifier (reclock)
open VerifierInputEndpoint (loaded observed)
open FiniteGateSet (basis)
open RoundSchedulePlan (Plan pad eval)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open RoundScheduleControl RoundScheduleCalls

open CompactReceiver (ordinary)
open MatrixSessionHybrid.PublicTrace (aborted)
open private OwfCommit.HonestChallenge.Strategy.update from OwfCommit.Arguments.Graph.HonestChallenge

variable {P : BitProtocol} {J : Round} (A : Program) (D : Draw P J)

def finish := SimulatorCoinsTrial.finish (reclock A J.size) P J D.guess D.perm D.tapes

theorem edge (n : ℕ) (H : History J.h) (live : H.stopped = none)
    (i : Fin (entries J.h)) (f : History J.h → Tree Bool J.d)
    (cont : ∀ K : History J.h, K.stopped = none →
      Same (play A D (n+2) ⟨i.val+1,K,[],none⟩) (f K))
    (k : ℕ) (t : Transcript) (len : t.length + k = P.rounds J.n) :
    Same (play A D (n+2+1+k) ⟨i.val,H,t,none⟩)
      (taped (reclock A J.size) P J H i (D.bit i) (D.tape i) k t fun tr =>
        let (tail,stop) := ordinary k tr
        let K := H.advance i (t ++ tail,stop)
        if aborted tr then finish A D (K,true) else f K) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.add_zero,play,taped]
    have done : ¬ t.length < P.rounds J.n := by omega
    simp only [command,dite_eq_left i.isLt,ite_eq_right done,issue,ordinary,List.append_nil,aborted,
      Bool.false_eq_true,ite_false]
    intro r ρ
    exact cont (H.advance i (t,none)) (by simp [History.advance,live]) ρ
  | succ k ih =>
    rw [Nat.add_succ,play,taped]
    have more : t.length < P.rounds J.n := by omega
    simp only [command,dite_eq_left i.isLt,ite_eq_left more]
    apply replies
    intro o x eq
    cases o with
    | none =>
      cases x with
      | some => simp at eq
      | none =>
        simp only [receive,ordinary,List.append_nil,aborted,ite_true]
        let K := H.advance i (t,some (D.incoming i t))
        have stop : K.stopped.isSome = true := by simp [K,History.advance,live]
        rw [show n+2+1+k = n+1+k+2 by omega]
        intro r ρ
        have done := RoundScheduleClose.close A D (n+1+k) K ρ
        rw [stop] at done
        exact done
    | some pair =>
      obtain ⟨v,c⟩ := pair
      cases x with
      | none => simp at eq
      | some x =>
        simp only [Option.map_some,Option.some.injEq] at eq
        subst v
        simp only [receive,ordinary,aborted]
        intro d ρ
        have r := ih (t ++ [(D.incoming i t,x.val)]) (by simp; omega) ρ
        simp only [List.append_assoc,List.cons_append,List.nil_append] at r
        exact r

def suffix (k : ℕ) (H : History J.h) :=
  protocol (reclock A J.size) P J D.bit (fun i => some (D.tape i))
    ((List.finRange (entries J.h)).drop k) (H,false) (finish A D)

theorem tail (i : Fin (entries J.h)) (H : History J.h) :
    suffix A D i.val H =
      taped (reclock A J.size) P J H i (D.bit i) (D.tape i) (P.rounds J.n) [] fun tr =>
        let (t,stop) := ordinary (P.rounds J.n) tr
        let K := H.advance i (t,stop)
        if aborted tr then finish A D (K,true) else suffix A D (i.val+1) K := by
  have cut : (List.finRange (entries J.h)).drop i.val =
      i :: (List.finRange (entries J.h)).drop (i.val+1) := by
    rw [List.drop_eq_getElem_cons (show i.val < (List.finRange (entries J.h)).length by simp)]
    simp
  rw [suffix,cut,protocol,session]
  apply congrArg (taped _ _ _ _ _ _ _ _ _)
  funext tr
  let U := ordinary (P.rounds J.n) tr
  change (if aborted tr then finish A D (H.advance i U,false || aborted tr)
    else protocol _ _ _ _ _ _ (H.advance i U,false || aborted tr) _) = _
  cases aborted tr <;> rfl

theorem allEdges (m k : ℕ) (count : k+m = entries J.h) (H : History J.h) (live : H.stopped = none) :
    Same (play A D (m*(P.rounds J.n+1)+2) ⟨k,H,[],none⟩) (suffix A D k H) := by
  induction m generalizing k H with
  | zero =>
    have done : (List.finRange (entries J.h)).drop k = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega)
    rw [suffix,done,protocol,Nat.zero_mul,show k = entries J.h by omega]
    intro r ρ
    have h := RoundScheduleClose.close A D 0 H ρ
    rw [live] at h
    exact h
  | succ m ih =>
    let i : Fin (entries J.h) := ⟨k,by omega⟩
    rw [show (m+1)*(P.rounds J.n+1)+2 = m*(P.rounds J.n+1)+2+1+P.rounds J.n by ring]
    rw [tail A D i H]
    intro r ρ
    have s := edge A D _ H live i (suffix A D (i.val+1))
      (ih (k+1) (by omega)) (P.rounds J.n) [] (by simp) ρ
    simpa only [List.nil_append] using s

theorem fixed {r : ℕ} (ρ : JointOperator J.d r) :
    (SimulatorCoinsTrial.fixed (reclock A J.size) P J D.guess D.perm D.tapes).apply true ρ =
      eval (build A D) (steps P J) [] ρ := by
  rw [eval_play]
  exact (allEdges A D (entries J.h) 0 (by simp) (History.start J.h) rfl ρ).symm

end
end OwfCommit.RoundScheduleEdges
