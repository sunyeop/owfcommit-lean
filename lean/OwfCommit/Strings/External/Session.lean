import OwfCommit.Strings.External.SessionMeans

/-!
# The actual score with independent position and length tapes

A padded position aborts. For a genuine position the independent tape
selects a length strictly beyond it. The branch score uses the measured
row and the retained state of the same execution at that length.
-/
namespace OwfCommit.LengthSession

open StringCommitment (Sender Uniform Public Generated Index indexWidth initial slot batch located
  terminalValue terminal_none terminal_mean onePosition allPositions position_finite)
open LengthTail (Length choose)
open NPStreamGraphScore (scoreMean scoreMean_congr)
open TerminalCircuitPaths (finite mean_bind)
open SharedOpening (blankState)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPhysical (circuit)
open SharedOpeningProgram (Hardware)
open OpeningMixture (score)
open NativeSenderOpening (test)
open private OwfCommit.NPApproximatePrefix.mean_pure from OwfCommit.Arguments.Provers.ApproximatePrefix
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (arm : Arms A) (n : ℕ)

theorem average_valid (b : Bool) (i : Index U n) (h : i.val < U n) :
    average P A arm n b i =
      scoreMean (PMF.uniformOfFintype (Bits (indexWidth (U n)))) (fun z =>
        let j : Fin (U n) := ⟨i.val,h⟩
        let l := choose j z
        scoreMean (batch P A n l.val (initial,blankState 0)) (fun y =>
          (arm n j l y.1).score P n (slot P n j.val y.1.1) b y.2.density)) := by
  rw [average,dite_eq_left h]
  rfl

theorem average_invalid (b : Bool) (i : Index U n) (h : U n ≤ i.val) :
    average P A arm n b i = 0 := by
  rw [average,dite_eq_right (Nat.not_lt.mpr h)]

variable (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))
    (a : Uniform A) (H : Implements P A arm n B k seed)

local notation "C₀" => circuit B n ⟨A.width n+k,seed.word⟩
local notation "L₀" => (fun _ : Transcript => true)

include a H in
theorem score_position (b : Bool) (i : Index U n) :
    scoreMean (onePosition P A n B k seed (P.rounds n) i) (terminalValue C₀ P n b) =
      average P A arm n b i := by
  by_cases h : i.val < U n
  · let j : Fin (U n) := ⟨i.val,h⟩
    let ν := PMF.uniformOfFintype (Bits (indexWidth (U n)))
    let f := fun (t : Sample P A n) (z : Bits (indexWidth (U n))) =>
      let l := choose j z
      scoreMean (remaining P A n j l t) (entry P A arm n b j l)
    have fin := sample_finite P A n j
    rw [position_eq P A n B k seed i h,mean_map _ _ _ fin,average,dite_eq_left h]
    refine (scoreMean_congr _ _ (fun t => scoreMean ν (f t))
      (sample_score P A arm n B k seed a H b j)).trans ?_
    refine (mean_swap _ ν fin (Set.toFinite _) f).trans ?_
    apply scoreMean_congr
    intro z _
    rw [atLength,batch_split]
    exact (mean_bind (sample P A n j) (remaining P A n j (choose j z))
      (entry P A arm n b j (choose j z)) fin (fun _ => finite _ _ [] _)).symm
  · rw [onePosition,dite_eq_right h,average,dite_eq_right h]
    exact (OwfCommit.NPApproximatePrefix.mean_pure _ _).trans (terminal_none ..)

include a H in
theorem realized_score (pos : 0 < P.rounds n) (b : Bool) :
    score (test C₀ P n L₀) P n b =
      scoreMean (StringCommitment.choose U n) (average P A arm n b) := by
  rw [terminal_mean,NativeSenderOpening.run,positions_run P A n B k seed a H _ pos le_rfl,
    allPositions,mean_bind _ _ _ (Set.toFinite _) (position_finite P A n B k seed (P.rounds n))]
  exact congrArg (scoreMean _) (funext (score_position P A arm n B k seed a H b))

include a H in
theorem actual_score (pos : 0 < P.rounds n) (b : Bool) :
    score (test (SenderMachine.interpreter.circuit P B n) P n L₀) P n b =
      scoreMean (StringCommitment.choose U n) (average P A arm n b) := by
  rw [ArgumentImplementationPhysical.actual,H.source]
  exact realized_score P A arm n B k seed a H pos b

include a H in
theorem actual_gap (pos : 0 < P.rounds n) :
    (test (SenderMachine.interpreter.circuit P B n) P n L₀).signedGap P n =
      scoreMean (StringCommitment.choose U n) (average P A arm n false) -
        scoreMean (StringCommitment.choose U n) (average P A arm n true) :=
  congrArg₂ (· - ·) (actual_score P A arm n B k seed a H pos false)
    (actual_score P A arm n B k seed a H pos true)

theorem compiled_score {P : BitProtocol} {A : Sender U} (ok : Public P) (a : Uniform A)
    (M : Generated U) (arm : Arms A) (G : Generates A arm) :
    ∃ B : Hardware, ∀ n b, score (test (SenderMachine.interpreter.circuit P B n) P n
      (fun _ => true)) P n b = scoreMean (StringCommitment.choose U n) (average P A arm n b) := by
  obtain ⟨B,k,_,h⟩ := compile ok a M arm G
  refine ⟨B,fun n b => ?_⟩
  obtain ⟨seed,H⟩ := h n
  exact actual_score P A arm n B (k n) seed a H (ok.positive n) b

end
end OwfCommit.LengthSession
