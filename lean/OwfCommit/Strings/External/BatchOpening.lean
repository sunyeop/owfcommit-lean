import OwfCommit.Strings.External.Batch

/-!
# Opening the supplied prefix after exactly that many sessions

Truncation selects the opening labels before verification. The
preparation, continuation effect and private register are unchanged.
The shorter experiment runs just its own sessions. No later messages
are generated or discarded.
-/
namespace OwfCommit.LengthBatch

open LengthBridge (Response resize Agrees)
open StringCommitment (Sender Result Row Memory initial batch batch_add test gap slot)
open StringOpening (Test)
open SharedOpening (blankState)
open TerminalCircuitArm (Coord)
open NPStreamGraphScore (scoreMean)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
set_option maxRecDepth 2600

/-- Keep exactly the indicated number of coordinates in the joint test.
The validity projector is then formed using these coordinates alone. -/
def restrictTest {l k : ℕ} (T : Test k) (h : l ≤ k) : Test l where
  dim := T.dim
  transcript i := T.transcript (Fin.castLE h i)
  bit i := T.bit (Fin.castLE h i)
  witness i := T.witness (Fin.castLE h i)
  state := T.state
  effect := T.effect
  state_pos := T.state_pos
  trace_le_one := T.trace_le_one
  effect_pos := T.effect_pos
  effect_le_one := T.effect_le_one
  classical_state i := T.classical_state (Fin.castLE h i)
  classical_effect i := T.classical_effect (Fin.castLE h i)

variable (P : BitProtocol) {m : ℕ → ℕ} (A : Sender m) (R : Response A)

/-- A change of controller at a session boundary preserves the complete
conditional state passed from the prefix to the suffix. -/
theorem splice (S : Response A) (U V : ℕ → ℕ) (n i j : ℕ) (z : Result A n)
    (a : FitsAt A n) :
    (batch P (resize A R U) n i z).bind (batch P (resize A S V) n j) =
      batch P A n (i+j) z := by
  rw [batch_add,← batch_resize_of_env P A R U n i z a]
  apply congrArg (PMF.bind _)
  funext y
  exact (batch_resize_of_env P A S V n j y a).symm

/-- All quantum gates and both operators agree on any fixed history.
These equalities impose no bounds on either length. -/
theorem opening_registers (S : Response A) (U V : ℕ → ℕ) (n : ℕ)
    (x : Row) (ρ : Memory A n) :
    let B := resize A R U
    let C := resize A S V
    B.prepare n x.1 x.2 = C.prepare n x.1 x.2 ∧
    B.read n x.1 x.2 = C.read n x.1 x.2 ∧
    B.accept n x.1 x.2 = C.accept n x.1 x.2 ∧
    (test P B n x ρ).state = (test P C n x ρ).state ∧
    (test P B n x ρ).effect = (test P C n x ρ).effect :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem restrict_resize (U V : ℕ → ℕ) (n : ℕ) (x : Row) (ρ : Memory A n)
    (h : V n ≤ U n) :
    restrictTest (test P (resize A R U) n x ρ) h =
      test P (resize A R V) n x ρ := rfl

private def labeled (n : ℕ) (x : Row) (ρ : Memory A n)
    (f : Coord (A.width n) → Fin (m n) → Bool × Message) : Test (m n) where
  dim := 2^A.width n
  transcript i _ := slot P n i.val x.1
  bit i a := (f a i).1
  witness i a := (f a i).2
  state := (test P A n x ρ).state
  effect := (test P A n x ρ).effect
  state_pos := (test P A n x ρ).state_pos
  trace_le_one := (test P A n x ρ).trace_le_one
  effect_pos := (test P A n x ρ).effect_pos
  effect_le_one := (test P A n x ρ).effect_le_one
  classical_state _ _ _ ne := (ne rfl).elim
  classical_effect _ _ _ ne := (ne rfl).elim

theorem restrict_original (U : ℕ → ℕ) (n : ℕ) (x : Row) (ρ : Memory A n)
    (h : m n ≤ U n) (e : Agrees A R) :
    restrictTest (test P (resize A R U) n x ρ) h = test P A n x ρ := by
  have labels : (fun i (j : Fin (m n)) => R n x.1 x.2 i j.val) = A.opening n x.1 x.2 :=
    funext fun i => funext fun j => e n x.1 x.2 i j
  exact congrArg (labeled P A n x ρ) labels

/-- A continuation can retain the whole transcript and state in
addition to using the supplied-length test. -/
theorem opening (U : ℕ → ℕ) (n l : ℕ) (h : l ≤ U n) (a : FitsAt A n)
    {Y : Type} (K : Result A n → Test l → PMF Y) :
    ((batch P (resize A R U) n l (initial,blankState 0)).bind fun z =>
        K z (restrictTest (test P (resize A R U) n z.1 z.2) h)) =
      (StringCommitment.committed P (resize A R (fun _ => l)) n).bind fun z =>
        K z (test P (resize A R (fun _ => l)) n z.1 z.2) := by
  rw [committed_of_env P A R U n l a]
  rfl

/-- Running exactly `l` sessions and restricting the opening labels to
those positions gives the gap of the sender resized to length `l`. -/
theorem supplied_gap (U : ℕ → ℕ) (n l : ℕ) (h : l ≤ U n) (a : FitsAt A n) :
    scoreMean (batch P (resize A R U) n l (initial,blankState 0)) (fun z =>
      (restrictTest (test P (resize A R U) n z.1 z.2) h).signedGap P n) =
    gap P (resize A R (fun _ => l)) n := by
  rw [committed_of_env P A R U n l a]
  rfl

/-- At the sender's own length the restricted test recovers its original
gap whenever the extended responses agree on valid positions. -/
theorem original_gap (U : ℕ → ℕ) (n : ℕ) (h : m n ≤ U n)
    (a : FitsAt A n) (e : Agrees A R) :
    scoreMean (batch P (resize A R U) n (m n) (initial,blankState 0)) (fun z =>
      (restrictTest (test P (resize A R U) n z.1 z.2) h).signedGap P n) = gap P A n := by
  rw [← batch_resize_of_env P A R U n _ _ a,gap]
  apply congrArg (scoreMean _)
  funext z
  rw [restrict_original P A R U n _ _ h e]

end
end OwfCommit.LengthBatch
