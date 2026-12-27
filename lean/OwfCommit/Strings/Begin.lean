import OwfCommit.Strings.BeginData
import OwfCommit.Strings.Loop
import OwfCommit.Strings.Boot

/-! The initial controller samples a fair index, runs the preceding
sessions within the public clock, and reports the first measured send. -/
namespace OwfCommit.StringCommitment

open StackProgramCode (Word)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits number)
open WordAlgorithmMul (times)
open WordAlgorithmPredicate (natLt)
open WordAlgorithmRelease (literal)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open ProverInitializationRepeat (Info)
open ProverInitializationCoins (fair)
open ProverInitializationLaunch (write)
open ArgumentImplementationCode (Boot)
open ArgumentImplementationJobs (WritesBoot)
open SharedOpening (blankState)
open NPStreamRounds (pair)

noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}
    {X : Type} {r n j : X → ℕ} {u : X → Word}
    {h : ∀ i, History (space P A (n i))}

private theorem prefix_info (ok : Public P) (a : Uniform A)
    (F : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits j)) (H : Tape r u h) :
    Info r u (fun _ => save) (fun i =>
      (many P A (n i) initial (j i)).limit (j i * sessionSteps P (n i))) h := by
  have L := times F J ((cost_code ok).get F N)
  have V := literal F (save initial)
  exact ProverInitializationBind.limit F L H
    (many_info ok a (x := fun _ => initial) F N J V H)
    (many_info ok a (x := fun _ => initial) F N J V (H.first F L))

theorem before_info (ok : Public P) (a : Uniform A) (M : Generated m)
    (F : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits j)) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => simulatePrefixAndSend P A (n i) (j i)) h := by
  have L := M.get F N
  have D := times F L ((cost_code ok).get F N)
  apply ProverInitializationBind.byTest F (natLt F J L)
  · intro Y p eq
    have lt (i) : j (p i) < m (n (p i)) := of_decide_eq_true (eq i)
    have E := F.restrict p
    have T := H.restrict p
    have B := D.restrict p
    have Q := prefix_info ok a E (N.restrict p) (J.restrict p) T
    have V := (prefix_info ok a E (N.restrict p) (J.restrict p) (T.first E B)).value
    simp only [simulatePrefixAndSend, ite_eq_left (lt _)]
    apply ProverInitializationBind.bind E B T Q
    exact emit_info a E (N.restrict p) (J.restrict p) V (T.rest E B)
  · intro Y p eq
    have ge (i) : ¬ j (p i) < m (n (p i)) := of_decide_eq_false (eq i)
    simp only [simulatePrefixAndSend, ite_eq_right (ge _)]
    exact ⟨literal (F.restrict p) [false], literal (F.restrict p) []⟩

theorem boot_uniform (ok : Public P) (a : Uniform A) (M : Generated m) :
    StringBoot.Uniform A.width (space P A) (samplePositionAndSend P A) := by
  intro X r u n h F N H
  have one := number F 1
  have W := a.width.get F N
  have E := (bits_code M).get F N
  have S := ProverInitializationAccess.tape F W E H
  let v := fun i => (fair (A.width (n i)) (space P A (n i))
    (indexWidth (m (n i)))).value ((h i).take 1)
  have V := (ProverInitializationAccess.tape F W E (H.first F one)).value
  have J := begin_index (v := v) M F N V
  unfold samplePositionAndSend
  apply ProverInitializationBind.bind F one H S
  exact before_info ok a M F N J (H.rest F one)

theorem boot_compile (ok : Public P) (a : Uniform A) (M : Generated m) :
    ∃ b : ∀ n, Boot (A.width n), WritesBoot id b ∧ ∀ n,
      (b n).run = ((samplePositionAndSend P A n).run (ticks P n m) (blankState 0)).map
        (NPStreamRounds.read pair) :=
  StringBoot.begins A.width (space P A) (fun n => ticks P n m) (samplePositionAndSend P A)
    a.width (space_code ok a M) (ticks_code ok M) (boot_valid a) (boot_uniform ok a M)

end
end OwfCommit.StringCommitment
