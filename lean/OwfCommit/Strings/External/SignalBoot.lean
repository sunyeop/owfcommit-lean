import OwfCommit.Strings.External.SignalBootBase
import OwfCommit.Strings.BeginData
import OwfCommit.Strings.Loop
import OwfCommit.Strings.Boot
import OwfCommit.Machines.WordAlgorithms.Sum

/-! The signal and test index use separate fair calls in a shared
workspace. Both calls generate valid commands on every history. The
compiled initial block preserves the joint law of the reply and memory. -/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Public Uniform Generated Index Memory indexWidth space many sessionSteps
  save ticks choose many_valid emit_valid bits_code space_code cost_code ticks_code
  many_info emit_info begin_index)
open StackProgramCode (Word)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmMul (times)
open WordAlgorithmSum (testLt numEq)
open WordAlgorithmSlice (join)
open WordAlgorithmPredicate (natLt)
open WordAlgorithmRelease (literal)
open ProverInitializationScript (Script History)
open ProverInitializationSend (Reply)
open ProverInitializationTape (Tape)
open ProverInitializationRepeat (Info)
open ProverInitializationCoins (fair)
open ProverInitializationLaunch (write)
open ArgumentImplementationCode (Boot)
open ArgumentImplementationJobs (WritesBoot)
open SharedOpening (blankState)
open NPStreamRounds (pair)
open FiniteGateSet (basis)

noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {P : BitProtocol} {U : ℕ → ℕ} {A : Sender U}

theorem before_valid (a : Uniform A) (n : ℕ) (s : Index U n) (i : ℕ) :
    (before P A n s i).Valid := by
  unfold before
  split
  · exact ((many_valid (P := P) a n (row A n s.val) i).limit _).bind _ (emit_valid a n i)
  · exact Script.valid_pure _

theorem bootAt_valid (a : Uniform A) (n : ℕ) (s : Index U n) : (bootAt P A n s).Valid := by
  have le : indexWidth (U n) ≤ space P A n := Nat.le_add_left _ _
  apply (ProverInitializationCoins.valid (A.width n) _ _ le).bind
  exact fun _ => before_valid a n s _

theorem boot_valid (a : Uniform A) (n : ℕ) : (boot P A n).Valid := by
  have le : indexWidth (U n) ≤ space P A n := Nat.le_add_left _ _
  apply (ProverInitializationCoins.valid (A.width n) _ _ le).bind
  exact fun _ => bootAt_valid a n _

theorem boot_run (P : BitProtocol) (A : Sender U) (n : ℕ) (ρ : Memory A n) :
    (boot P A n).run (1 + ticks P n U) ρ =
      (choose U n).bind fun s => (bootAt P A n s).run (ticks P n U) ρ := by
  have le : indexWidth (U n) ≤ space P A n := Nat.le_add_left _ _
  rw [boot,Script.bind_run,ProverInitializationCoins.run _ _ _ le,PMF.bind_map,
    choose,← PermutationDecoder.map_uniform (basis (indexWidth (U n))),PMF.bind_map]
  rfl

variable {X : Type} {r n j : X → ℕ} {u : X → Word}
    {s : ∀ i, Index U (n i)} {h : ∀ i, History (space P A (n i))}

theorem row_info (a : Uniform A) (F : Fits r u) (N : Computes r u (digits n))
    (S : Computes r u (digits fun i => (s i).val)) :
    Computes r u (fun i => save (row A (n i) (s i).val)) := by
  have C := a.cap.get F N
  have L : Computes r u (digits fun i => min (s i).val (A.cap (n i))) := by
    apply numEq (testLt F S C S C)
    intro i
    split
    · next lt => exact (min_eq_left lt.le).symm
    · next ge => exact (min_eq_right (le_of_not_gt ge)).symm
  exact join F (WordAlgorithmHistory.empty F) L

private theorem prefix_info (ok : Public P) (a : Uniform A)
    (F : Fits r u) (N : Computes r u (digits n))
    (S : Computes r u (digits fun i => (s i).val))
    (J : Computes r u (digits j)) (H : Tape r u h) :
    Info r u (fun _ => save) (fun i =>
      (many P A (n i) (row A (n i) (s i).val) (j i)).limit (j i * sessionSteps P (n i))) h := by
  have L := times F J ((cost_code ok).get F N)
  let x := fun i => row A (n i) (s i).val
  have V := row_info (s := s) a F N S
  exact ProverInitializationBind.limit F L H
    (many_info ok a (x := x) F N J V H)
    (many_info ok a (x := x) F N J V (H.first F L))

theorem before_info (ok : Public P) (a : Uniform A) (M : Generated U)
    (F : Fits r u) (N : Computes r u (digits n))
    (S : Computes r u (digits fun i => (s i).val))
    (J : Computes r u (digits j)) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => before P A (n i) (s i) (j i)) h := by
  have L := M.get F N
  have D := times F L ((cost_code ok).get F N)
  apply ProverInitializationBind.byTest F (natLt F J L)
  · intro Y p eq
    have lt (i) : j (p i) < U (n (p i)) := of_decide_eq_true (eq i)
    have E := F.restrict p
    have T := H.restrict p
    have B := D.restrict p
    have Q := prefix_info ok a (s := fun i => s (p i)) E (N.restrict p) (S.restrict p)
      (J.restrict p) T
    have V := (prefix_info ok a (s := fun i => s (p i)) E (N.restrict p) (S.restrict p)
      (J.restrict p) (T.first E B)).value
    simp only [before, ite_eq_left (lt _)]
    apply ProverInitializationBind.bind E B T Q
    exact emit_info a E (N.restrict p) (J.restrict p) V (T.rest E B)
  · intro Y p eq
    have ge (i) : ¬ j (p i) < U (n (p i)) := of_decide_eq_false (eq i)
    simp only [before, ite_eq_right (ge _)]
    exact ⟨literal (F.restrict p) [false], literal (F.restrict p) []⟩

private theorem draw_info (a : Uniform A) (M : Generated U)
    (f : ∀ i, Index U (n i) → Script (2^A.width (n i)) (space P A (n i)) Reply)
    (F : Fits r u) (N : Computes r u (digits n)) (H : Tape r u h)
    (step : ∀ b : ∀ i, Index U (n i), Computes r u (digits fun i => (b i).val) →
      Info r u (fun _ => write) (fun i => f i (b i)) (fun i => (h i).drop 1)) :
    Info r u (fun _ => write) (fun i =>
      (fair (A.width (n i)) (space P A (n i)) (indexWidth (U (n i)))).bind 1
        (fun x => f i (basis _ x))) h := by
  have one := number F 1
  have W := a.width.get F N
  have E := (bits_code M).get F N
  have Q := ProverInitializationAccess.tape F W E H
  let v := fun i => (fair (A.width (n i)) (space P A (n i))
    (indexWidth (U (n i)))).value ((h i).take 1)
  have V := (ProverInitializationAccess.tape F W E (H.first F one)).value
  have J := begin_index (v := v) M F N V
  apply ProverInitializationBind.bind F one H Q
  exact step (fun i => basis _ (v i)) J

theorem bootAt_info (ok : Public P) (a : Uniform A) (M : Generated U)
    (F : Fits r u) (N : Computes r u (digits n))
    (S : Computes r u (digits fun i => (s i).val)) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => bootAt P A (n i) (s i)) h := by
  apply draw_info a M (fun i j => before P A (n i) (s i) j.val) F N H
  intro b J
  exact before_info ok a M (s := s) F N S J (H.rest F (number F 1))

theorem boot_uniform (ok : Public P) (a : Uniform A) (M : Generated U) :
    StringBoot.Uniform A.width (space P A) (boot P A) := by
  intro X r u n h F N H
  apply draw_info a M (fun i => bootAt P A (n i)) F N H
  intro b J
  exact bootAt_info ok a M (s := b) F N J (H.rest F (number F 1))

theorem boot_compile (ok : Public P) (a : Uniform A) (M : Generated U) :
    ∃ b : ∀ n, Boot (A.width n), WritesBoot id b ∧ ∀ n,
      (b n).run = (choose U n).bind fun s =>
        ((bootAt P A n s).run (ticks P n U) (blankState 0)).map (NPStreamRounds.read pair) := by
  have F := ArgumentImplementationJobs.unary_room id
  have T : Generated (fun n => 1 + ticks P n U) := plus F (number F 1) (ticks_code ok M)
  obtain ⟨b,W,H⟩ := StringBoot.begins A.width (space P A) (fun n => 1 + ticks P n U)
    (boot P A) a.width (space_code ok a M) T (boot_valid a) (boot_uniform ok a M)
  refine ⟨b,W,fun n => ?_⟩
  rw [H,boot_run,PMF.map_bind]

end
end OwfCommit.PublicLength
