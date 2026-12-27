import OwfCommit.Strings.External.SessionPositions

/-!
# Averaging the independent draw after the live session

Prefix and suffix share the measured private state. Only the fresh
length tape can be moved outside the expectation over the prefix.
Finite support justifies this exchange even for signed functions.
-/
namespace OwfCommit.LengthSession

open StringCommitment (Sender Uniform Memory Result Legal Row Cut indexWidth slot many_reach
  initial batch catRow window located terminalValue)
open LengthTail (Length choose tail_run)
open SharedOpening (blankState)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPhysical (circuit)
open SharedOpeningProgram (Hardware)
open NPStreamGraphScore (scoreMean scoreMean_congr)
open TerminalCircuitPaths (finite mean_bind)
open private OwfCommit.NPApproximatePrefix.mean_map
  OwfCommit.NPApproximatePrefix.mean_on from OwfCommit.Arguments.Provers.ApproximatePrefix
open private OwfCommit.StringCommitment.traffic_append from OwfCommit.Strings.Reach
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 980000
set_option maxRecDepth 3000

section Finite

variable {X Y : Type}

theorem mean_on (μ : PMF X) (h : μ.support.Finite) (f : X → ℝ) :
    scoreMean μ f = ∑ x ∈ h.toFinset, (μ x).toReal * f x :=
  OwfCommit.NPApproximatePrefix.mean_on μ f h.toFinset
    (fun _ hx => h.mem_toFinset.mpr hx)

theorem mean_swap (μ : PMF X) (ν : PMF Y) (h : μ.support.Finite) (k : ν.support.Finite)
    (f : X → Y → ℝ) :
    scoreMean μ (fun x => scoreMean ν (f x)) =
      scoreMean ν (fun y => scoreMean μ (fun x => f x y)) := by
  simp only [mean_on μ h,mean_on ν k,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

theorem mean_map (μ : PMF X) (g : X → Y) (f : Y → ℝ) (h : μ.support.Finite) :
    scoreMean (μ.map g) f = scoreMean μ (fun x => f (g x)) :=
  OwfCommit.NPApproximatePrefix.mean_map μ g f h

end Finite

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (arm : Arms A) (n : ℕ)

def entry (b : Bool) (i : Fin (U n)) (l : Length (U n) i.val) (y : Result A n) : ℝ :=
  (arm n i l y.1).score P n (slot P n i.val y.1.1) b y.2.density

def atLength (b : Bool) (i : Fin (U n)) (l : Length (U n) i.val) : ℝ :=
  scoreMean (batch P A n l.val (initial,blankState 0)) (entry P A arm n b i l)

def average (b : Bool) (i : StringCommitment.Index U n) : ℝ :=
  if h : i.val < U n then
    scoreMean (PMF.uniformOfFintype (Bits (indexWidth (U n))))
      (fun z => atLength P A arm n b ⟨i.val,h⟩ (choose ⟨i.val,h⟩ z))
  else 0

theorem slot_after (a : Uniform A) (q : Cut P A n (P.rounds n)) (ρ : Memory A n)
    (j : ℕ) (y : Result A n)
    (hy : y ∈ (batch P A n j ((q.history,q.x.2),ρ)).support) :
    slot P n q.i.val y.1.1 = q.t := by
  have legal : Legal P A n (q.history,q.x.2) :=
    ⟨OwfCommit.StringCommitment.traffic_append q.past.1 q.now,q.past.2⟩
  obtain ⟨_,_,s,pre⟩ := many_reach a n _ j ρ y legal hy
  change y.1.1 = (q.x.1 ++ q.t) ++ s at pre
  rw [slot,pre,List.append_assoc,← q.len,List.drop_left]
  simpa only [q.len_t] using (List.take_left (l₁ := q.t) (l₂ := s))

theorem after_eq (a : Uniform A) (q : Cut P A n (P.rounds n)) (ρ : Memory A n) (b : Bool) :
    after P A arm n q ρ b =
      scoreMean (PMF.uniformOfFintype (Bits (indexWidth (U n)))) (fun z =>
        let l := choose q.i z
        scoreMean (batch P A n (l.val-(q.i.val+1)) ((q.history,q.x.2),ρ))
          (entry P A arm n b q.i l)) := by
  rw [after,tail_run,mean_bind _ _ _ (Set.toFinite _) (fun z => by
    rw [PMF.support_map]
    exact (finite _ _ [] _).image _)]
  apply scoreMean_congr
  intro z _
  have fin : (batch P A n ((choose q.i z).val-(q.i.val+1)) ((q.history,q.x.2),ρ)).support.Finite :=
    finite _ _ [] _
  dsimp only
  rw [mean_map _ _ _ fin]
  apply scoreMean_congr
  intro y hy
  rw [entry,slot_after P A n a q ρ _ y hy]

variable (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))

local notation "C₀" => circuit B n ⟨A.width n+k,seed.word⟩

theorem sample_score (a : Uniform A) (H : Implements P A arm n B k seed)
    (b : Bool) (i : Fin (U n)) (t : Sample P A n) (ht : t ∈ (sample P A n i).support) :
    terminalValue C₀ P n b (located P A n B k seed i t.1 t.2.1 t.2.2) =
      scoreMean (PMF.uniformOfFintype (Bits (indexWidth (U n)))) (fun z =>
        let l := choose i z
        scoreMean (remaining P A n i l t) (entry P A arm n b i l)) := by
  obtain ⟨hx,hy⟩ := sample_support P A n i t ht
  let q := window P A n a (P.rounds n) i t.1 t.2.1 t.2.2 hx hy
  exact (H.finish q t.2.2.2 b).trans (after_eq P A arm n a q t.2.2.2 b)

end
end OwfCommit.LengthSession
