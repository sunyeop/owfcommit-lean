import OwfCommit.Simulation.Randomness.Mean

/-! Sampling the missing sender tapes before an adaptive interaction.
Only coordinates of the unvisited suffix matter. The next public trace
can still affect every subsequent request and can abort the interaction. -/
namespace OwfCommit.SimulatorCoinsFresh

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptivePath AdaptiveVerifierProgram AdaptiveVerifierTree
open SimulatorCoinsMean
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {Ω : Type} {r : ℕ} (A : Program) (P : BitProtocol) (J : Round)

/-- An independent draw used by the continuation may precede every
measurement of a session whose own sender tape is already fixed. -/
theorem taped_avg {X : Type} [Fintype X]
    (hist : History J.h) (edge : Fin (entries J.h)) (b : Bool) (s : Bits (P.senderCoins J.n))
    (k : ℕ) (current : Transcript)
    (next : PublicTrace (↥(alphabet A J.n)) k → Tree Ω J.d)
    (family : X → PublicTrace (↥(alphabet A J.n)) k → Tree Ω J.d)
    (z : Ω) (ρ : JointOperator J.d r)
    (agree : ∀ trace (σ : JointOperator J.d r),
      (next trace).apply z σ = avg (fun x => (family x trace).apply z σ)) :
    (taped A P J hist edge b s k current next).apply z ρ =
      avg (fun x => (taped A P J hist edge b s k current (family x)).apply z ρ) := by
  induction k generalizing current ρ with
  | zero => exact agree () ρ
  | succ k ih =>
    simp only [taped,Tree.bind_apply]
    rw [← avg_sum]
    apply Finset.sum_congr rfl
    intro answer _
    cases answer with
    | none => exact agree _ _
    | some u => exact ih _ _ _ _ (fun trace => agree _)

abbrev Saved (P : BitProtocol) (J : Round) :=
  Fin (entries J.h) → Option (Bits (P.senderCoins J.n))

variable (bits : Fin (entries J.h) → Bool)

theorem protocol_congr (left right : Saved P J) (edges : List (Fin (entries J.h)))
    (hist : Context J) (finish : Context J → Tree Ω J.d)
    (same : ∀ i ∈ edges, left i = right i) :
    protocol A P J bits left edges hist finish = protocol A P J bits right edges hist finish := by
  induction edges generalizing hist with
  | nil => rfl
  | cons i rest ih =>
    rw [protocol,protocol,same i List.mem_cons_self]
    apply congrArg (session A P J hist.1 i (bits i) (right i))
    funext trace
    dsimp only
    split
    · rfl
    · exact ih _ (fun j hj => same j (List.mem_cons_of_mem i hj))

def fill (saved : Saved P J) (s : TapeVector P J.n J.h) : Saved P J :=
  fun i => some ((saved i).getD (s (AdaptiveFairDraw.edgeIndex J.h i)))

/-- For distinct edge positions the original dynamic sampler can be
evaluated by first drawing a whole auxiliary vector of independent bits.
The continuation can retain any of the fixed input tapes. -/
theorem protocol_avg (saved : Saved P J) (edges : List (Fin (entries J.h)))
    (hist : Context J) (finish : Context J → Tree Ω J.d)
    (z : Ω) (ρ : JointOperator J.d r) (distinct : edges.Nodup) :
    (protocol A P J bits saved edges hist finish).apply z ρ =
      avg (fun s : TapeVector P J.n J.h =>
        (protocol A P J bits (fill P J saved s) edges hist finish).apply z ρ) := by
  induction edges generalizing hist ρ with
  | nil => exact (avg_const (X := TapeVector P J.n J.h) ((finish hist).apply z ρ)).symm
  | cons i rest ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    let e := AdaptiveFairDraw.edgeIndex J.h i
    let next (a : Saved P J) (trace : PublicTrace (↥(alphabet A J.n)) (P.rounds J.n)) :=
      let after := advance A P J i hist trace
      if MatrixSessionHybrid.PublicTrace.aborted trace then finish after
      else protocol A P J bits a rest after finish
    have step (s : Bits (P.senderCoins J.n)) :
        (taped A P J hist.1 i (bits i) s (P.rounds J.n) [] (next saved)).apply z ρ =
        avg (fun t : TapeVector P J.n J.h =>
          (taped A P J hist.1 i (bits i) s (P.rounds J.n) [] (next (fill P J saved t))).apply z ρ) := by
      apply taped_avg A P J
      intro trace σ
      dsimp only [next]
      by_cases stopped : MatrixSessionHybrid.PublicTrace.aborted trace
      · simp only [stopped,ite_true,avg_const]
      · simp only [stopped]
        exact ih _ σ tail
    change (session A P J hist.1 i (bits i) (saved i) (next saved)).apply z ρ =
      avg (fun t : TapeVector P J.n J.h =>
        (session A P J hist.1 i (bits i) (fill P J saved t i) (next (fill P J saved t))).apply z ρ)
    cases atHead : saved i with
    | some s =>
      have head (t : TapeVector P J.n J.h) : fill P J saved t i = some s := by simp [fill,atHead]
      simp only [head]
      exact step s
    | none =>
      have head (t : TapeVector P J.n J.h) : fill P J saved t i = some (t e) := by
        simp [fill,atHead,e]
      have unchanged (t : TapeVector P J.n J.h) (s : Bits (P.senderCoins J.n)) :
          next (fill P J saved (Function.update t e s)) = next (fill P J saved t) := by
        funext trace
        dsimp only [next]
        split
        · rfl
        apply protocol_congr
        intro j hj
        have ne : AdaptiveFairDraw.edgeIndex J.h j ≠ e := by
          intro eq
          exact absent ((AdaptiveFairDraw.edgeIndex J.h).injective eq ▸ hj)
        simp only [fill,Function.update_of_ne ne]
      rw [session,avg_bind (AdaptiveFairDraw.bits_law J.d (P.senderCoins J.n)),
        ← avg_update e (fun t : TapeVector P J.n J.h =>
          (session A P J hist.1 i (bits i) (fill P J saved t i) (next (fill P J saved t))).apply z ρ)]
      apply avg_congr
      intro s
      simp only [head,Function.update_self,unchanged]
      exact step s

end
end OwfCommit.SimulatorCoinsFresh
