import OwfCommit.Circuits.Participants.VerifierCostSource
import OwfCommit.Circuits.Participants.VerifierCostPhases

/-!
# Repeated executions with the retained register

An optional outer list of attempts is distinct from the prescribed
`logSquaredRounds` inside each execution. The private register is passed
through all of them. We can also extract the selector, active gates and
environment counts from the charged lists.
-/
namespace OwfCommit.CircuitVerifierCost

open ArgumentReduction ClassicalInteraction
open CircuitModel (Network)
open CircuitSelector (Tables Source)
open WordAlgorithmGrowth
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open InputSizedVerifier (native)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (B : Network) (T : Tables) (P : BitProtocol)

/-- Count the actual enabled word and all its switch evaluations, plus
one measurement or discard per environment wire. -/
def Event.arrayCost : Event → ℕ
  | .reply q | .challenge q | .terminal q =>
    let s := q.round.size
    let d := q.round.d
    let w := q.encode
    (T.call.array (key B s d w) (B.gates.limit s)).word.length +
      selectorCost B T s d w + (B.denote.select s d w).1.env
  | .register _ | .reset _ => 0

theorem arrayCost_le (e : Event) : e.arrayCost B T ≤ e.work B T := by
  cases e with
  | reply q | challenge q | terminal q =>
    have count := (T.call.array (key B q.round.size q.round.d q.encode)
      (B.gates.limit q.round.size)).word_length_le
    simp only [Event.arrayCost,Event.work,callCost,packetCost]
    omega
  | _ => exact Nat.zero_le _

theorem arrayTotal_le (l : List Event) : (l.map (Event.arrayCost B T)).sum ≤ cost B T l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih => exact Nat.add_le_add (arrayCost_le B T e) ih

variable (S : RoundFamily native) (select : Network → Hardware)

def repeated (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) :=
  SequentialVerifier.sequence (ws.map fun w => (Network.views D S select).real B P n x w d)

theorem attempts (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) :
    ∀ j, ∃ l, Path B ((repeated D B P S select n x d ws).kraus () j) l ∧
      l.length ≤ ws.length * (calls P n (D.target n x).vertices + 1) ∧
      ws.length * K.graphTime D.program n x + cost B T l ≤ ws.length * time D B T P n x d := by
  induction ws with
  | nil =>
    intro _
    exact ⟨[],.idle d,by simp,by simp [cost]⟩
  | cons w ws ih =>
    intro j
    let A := (Network.views D S select).real B P n x w d
    let I := repeated D B P S select n x d ws
    let ij : Fin (A.rank ()) × Fin (I.rank ()) := finProdFinEquiv.symm j
    obtain ⟨l,path,len,bill⟩ := real D B T P S select n x w d ij.1
    obtain ⟨t,post,len',bill'⟩ := ih ij.2
    refine ⟨l ++ t,.mul path post,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add len' len
    · have append : cost B T (l ++ t) = cost B T l + cost B T t := by
        simp [cost]
      rw [append,List.length_cons,Nat.succ_mul,Nat.succ_mul]
      omega

theorem attempts_poly (H : T.Implements (Source.network B)) (p : Poly id P.rounds)
    (x : ℕ → Message) (d : ℕ → ℕ) (ws : ℕ → List Message)
    (px : Poly id fun n => (x n).length) (pd : Poly id fun n => Nat.clog 2 (d n))
    (pa : Poly id fun n => (ws n).length) :
    Poly id (fun n => (ws n).length * time D B T P n (x n) (d n)) :=
  pa.mul (restricted D B T P H p x d px pd)

end
end OwfCommit.CircuitVerifierCost
