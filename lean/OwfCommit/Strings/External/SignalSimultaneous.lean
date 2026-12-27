import OwfCommit.Strings.External.SignalBudget

/-!
# A uniform binding bound over public inputs and session counts

Fix a circuit for at most `L n` sessions. For public input `s` and count
`l ≤ L n`, run exactly `l` sessions and verify just those coordinates.
The test uses the history and private state at this boundary, without
running the remaining sessions.
-/
namespace OwfCommit.PublicLength.Circuit

open WordAlgorithmGrowth (Poly)
open CircuitStringCommitment (Sender Result)
open FrontierCircuit.Strings (Uniform uniform_iff batch trial)
open StringCommitment (Public)
open LengthBridge (resize Response Agrees extend_sender)
open LengthBatch (restrictTest)
open NPStreamGraphScore (scoreMean)
open SharedOpening (blankState)
open StackProgramUnary (ones)
open FixedExecution (execution)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000
set_option maxRecDepth 3200

variable (P : BitProtocol) {L m : ℕ → ℕ} (A : Sender L)
  (R : Response A.compile) (a : Uniform A) (e : Agrees A.compile R)
  (n s : ℕ)

/-- Run the chosen number of sessions from the empty transcript, the
unary word `1^s` in classical control and a blank quantum register. -/
def prefixLaw (l : ℕ) := batch P A n (([],ones s),blankState 0) l

/-- Expected signed gap of the opening test restricted to the coordinates
of the sessions that actually ran. -/
def prefixGap (l : ℕ) (le : l ≤ L n) : ℝ :=
  scoreMean (prefixLaw P A n s l)
    (fun z => (restrictTest (trial P A n z) le).signedGap P n)

include a in
theorem prefix_law (m : ℕ → ℕ) :
    prefixLaw P A n s (m n) = PublicLength.law P (resize A.compile R m) n s := by
  have b := ((uniform_iff _).mp a).uniform
  exact (FrontierCircuit.Strings.batch_eq P A n _ _).trans
    ((CircuitStringCommitment.batch_eq P A n b _ _).trans
      (LengthBatch.batch_resize P A.compile R m n _ _ b.compile))

include e in
theorem prefix_test (le : m n ≤ L n) (z : Result A n) :
    restrictTest (trial P A n z) le =
      StringCommitment.test P (resize A.compile R m) n z.1 z.2 := by
  rw [FrontierCircuit.Strings.trial_eq,CircuitStringCommitment.trial_eq,
    ← LengthBatch.restrict_original P A.compile R L n z.1 z.2 le_rfl e]
  rfl

include a e in
/-- Resizing preserves the distribution after any randomized continuation
that can inspect the final transcript, classical control, retained quantum
state and restricted opening test. -/
theorem prefix_continuation_eq (le : m n ≤ L n) {Y : Type}
    (K : Result A n → StringOpening.Test (m n) → PMF Y) :
    ((prefixLaw P A n s (m n)).bind fun z => K z (restrictTest (trial P A n z) le)) =
      (PublicLength.law P (resize A.compile R m) n s).bind fun z =>
        K z (StringCommitment.test P (resize A.compile R m) n z.1 z.2) := by
  rw [prefix_law P A R a]
  apply congrArg (PMF.bind _)
  funext z
  rw [prefix_test P A R e n le]

include a e in
theorem prefix_eq (le : m n ≤ L n) :
    prefixGap P A n s (m n) le =
      PublicLength.gap P (resize A.compile R m) n s := by
  rw [prefixGap,PublicLength.gap,prefix_law P A R a]
  apply congrArg (scoreMean _)
  funext z
  rw [prefix_test P A R e n le]

/-- At the declared length the prefix experiment is the full experiment. -/
theorem prefixGap_full_length : prefixGap P A n s (L n) le_rfl = gap P n s A := rfl

/-- Choose one negligible bound after fixing the sender and before
quantifying over the security parameter, public input and session count. -/
def Simultaneous (P : BitProtocol) (L G : ℕ → ℕ) : Prop :=
  ∀ B : Sender L, Uniform B → ∃ η : ℕ → ℝ≥0∞, Negligible η ∧
    ∀ n s, s ≤ G n → ∀ l (le : l ≤ L n),
      ENNReal.ofReal |prefixGap P B n s l le| ≤ η n

/-- For each parameter, maximize the absolute gap over a finite rectangle.
Binding for arbitrary polynomially bounded schedules applies to the
maximizers, so the proof needs no algorithm to find them. -/
theorem simultaneous {P : BitProtocol} (ok : Public P) (single : CollapseBinding execution P)
    (p : Poly id L) {G : ℕ → ℕ} (q : Poly id G) : Simultaneous P L G := by
  intro B b
  obtain ⟨T,right,all⟩ := extend_sender ((uniform_iff _).mp b).uniform.compile
  let X := fun n => Fin (G n+1) × Fin (L n+1)
  let w := fun n (i : X n) => ENNReal.ofReal
    |prefixGap P B n i.1.val i.2.val (Nat.le_of_lt_succ i.2.isLt)|
  have pick (j : ℕ) := Finset.exists_max_image (Finset.univ : Finset (X j)) (w j)
    (Finset.univ_nonempty)
  choose t _ best using pick
  let u := fun n => (t n).1.val
  let v := fun n => (t n).2.val
  have uq : ∀ n, u n ≤ G n := fun n => Nat.le_of_lt_succ (t n).1.isLt
  have vp : ∀ n, v n ≤ L n := fun n => Nat.le_of_lt_succ (t n).2.isLt
  refine ⟨fun n => w n (t n),?_,fun n s hs l hl =>
    best n (⟨s,Nat.lt_succ_of_le hs⟩,⟨l,Nat.lt_succ_of_le hl⟩) (Finset.mem_univ _)⟩
  have z := PublicLength.binding ok single (p.mono vp) (q.mono uq) _ (all v)
  have eq (j : ℕ) : w j (t j) =
      ENNReal.ofReal |PublicLength.gap P (resize B.compile T v) j (u j)| := by
    exact congrArg (fun x : ℝ => ENNReal.ofReal |x|)
      (prefix_eq P B T b right j (u j) (vp j))
  simp only [eq]
  exact z

end
end OwfCommit.PublicLength.Circuit
