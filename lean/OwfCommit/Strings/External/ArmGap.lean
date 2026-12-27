import OwfCommit.Strings.External.Arm
import OwfCommit.Strings.External.Rail

/-!
# The signed gap of the measured string opening

Padding preserves the sender's preparation on the clean subspace. For
each retained prefix the zero input of the two-rail test has exactly
the corresponding subnormalized branch of the jointly verified state.
-/
namespace OwfCommit.LengthArm

open Matrix SimulatorCost EdgeDephasing
open LengthBridge (resize Response)
open LengthReflect (Implementation reflection)
open LengthTail (Length)
open LengthRail (run_gap_insert source_support goal)
open LengthPositive (delta positive source)
open StringCommitment (Row Sender valid earlier outputs slot Memory test)
open TerminalCircuitArm (Coord marked marked_score branch)
open TerminalCircuitControlled (display lift)
open TerminalCircuitCases (clean)
open ArgumentImplementationPad (position matrix)
open CHVBranchTransport (embed embed_embed)
open CHVStartupWirePadding (pairBasis padWord run_pad_entry)
open OpeningTerminalRail (prepareWord readWord)
open TerminalCircuitRail (accept forget)
open VerifierInputWalk (Steps)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800

open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

variable {p k f : ℕ}

private theorem padded (k : ℕ) (prep : Steps p) :
    run (padWord k prep) * ProverResponseLaw.insert (position p k) =
      ProverResponseLaw.insert (position p k) * run prep := by
  ext i j : 1
  obtain ⟨⟨a,b⟩,rfl⟩ := (pairBasis p k).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change run (padWord k prep) (pairBasis p k (a,b)) (pairBasis p k (j,0)) = _
  rw [run_pad_entry]
  by_cases h : b = 0
  · subst b
    rw [ite_eq_left rfl]
    exact (OwfCommit.NativeResponseSectors.insert_mul_entry (run prep) (position p k) a j).symm
  · rw [ite_eq_right h]
    symm
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨s,e⟩
    exact h (congrArg Prod.snd ((pairBasis p k).injective e.symm))

private theorem branch_density (prep : Steps p) (U : Steps (p+k))
    (ok bit : Coord p → Bool) (tag : Coord p → Bits f)
    (σ : Operator (2^p)) (y : Bits f) :
    embed (branch (r := 2) (position p k) (padWord k prep)
      (fun a => ok (base p k a) && !(bit (base p k a)))
      (fun a => tag (base p k a)) (prepareWord U) y) σ =
    embed (run (prepareWord U) * (lift (p+k) * matrix p k))
      (selection (source ok bit tag y) (embed (run prep) σ)) := by
  let event := fun a => (ok (base p k a) && !(bit (base p k a))) &&
    decide (tag (base p k a) = y)
  have labels (a : Coord p) : event (position p k a) = source ok bit tag y a := by
    simp only [event,source,base_position]
  rw [branch,matrix,clean,
    OpeningTerminalCoherent.filter_columns (position p k) event _ labels _ _ (padded k prep),
    selection_eq_conjugation]
  simp only [matrix,lift,embed,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem marked_gap (P : BitProtocol) (n : ℕ) (t : Transcript)
    (prep : Steps p) (U : Steps (p+k)) (M : Operator (2^p))
    (rotation : run U * matrix p k = matrix p k * M)
    (ok bit : Coord p → Bool) (wit : Coord p → Message) (tag : Coord p → Bits f)
    (verified : ∀ a, ok a = true → P.verify n t (bit a) (wit a) = true)
    (σ : Operator (2^p)) :
    let a := marked (r := 2) (position p k) (blank p k) (padWord k prep)
      (fun z => ok (base p k z) && !(bit (base p k z)))
      (fun z => tag (base p k z)) (prepareWord U) (readWord U)
      (fun z => bit (base p k (forget z)) :: wit (base p k (forget z)))
      (fun _ => True) accept
    a.score P n t false σ - a.score P n t true σ =
      delta ok (goal bit wit P n t) bit tag M (embed (run prep) σ) := by
  dsimp only
  rw [marked_score,marked_score,delta]
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [branch_density]
  exact run_gap_insert U (fun a => bit (base p k a)) (fun a => wit (base p k a))
    P n t (position p k) M bit wit rotation
    (fun a => congrArg bit (base_position p k a))
    (fun a => congrArg wit (base_position p k a)) _
    (source_support bit wit P n t ok tag y verified (embed (run prep) σ))

/-- Exact equality for the actual arm at any sampled length and retained
memory. The reflection and preparation are the sender's original ones. -/
theorem gap (P : BitProtocol) {m : ℕ → ℕ} (A : Sender m) (R : Response A)
    (W : Implementation A) (n : ℕ) {u : ℕ} (i : Fin u) (l : Length u i.val)
    (x : Row) (ρ : Memory A n) :
    (arm P A R W n i l x).score P n (slot P n i.val x.1) false ρ.density -
    (arm P A R W n i l x).score P n (slot P n i.val x.1) true ρ.density =
      positive P (resize A R (fun _ => l.val)) n x ρ ⟨i.val,l.property.1⟩ := by
  let B := resize A R (fun _ => l.val)
  let j : Fin l.val := ⟨i.val,l.property.1⟩
  exact marked_gap P n (slot P n i.val x.1) (A.prepare n x.1 x.2) (W.steps n x)
    (reflection A n x) (W.clean n x) (valid P B n x) (fun a => (outputs B n x a j).1)
    (fun a => (outputs B n x a j).2) (earlier B n x j)
    (fun _ h => (test P B n x ρ).valid_at P n h j) ρ.density

end
end OwfCommit.LengthArm
