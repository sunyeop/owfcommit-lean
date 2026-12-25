import V19StringBeginData
import V19StringLoop
import V19StringBoot

/-! The initial controller samples a fair index, runs the preceding
sessions within the public clock, and reports the first measured send. -/
namespace OwfCommit.V19String

open V19StackProofCode (Word)
open V19RoutineProofCalc (Fits Computes)
open V19RoutineProofJoin (digits number)
open V19RoutineProofMul (times)
open V19RoutineProofPredicate (natLt)
open V19RoutineProofRelease (literal)
open V19BootProofScript (History)
open V19BootProofTape (Tape)
open V19BootProofRepeat (Info)
open V19BootProofCoins (fair)
open V19BootProofLaunch (write)
open V19BridgeProofCode (Boot)
open V19BridgeProofJobs (WritesBoot)
open V19SharedOpening (blankState)
open V19NPStreamRounds (pair)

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
      (many P A (n i) initial (j i)).limit (j i * cost P (n i))) h := by
  have L := times F J ((cost_code ok).get F N)
  have V := literal F (save initial)
  exact V19BootProofBind.limit F L H
    (many_info ok a (x := fun _ => initial) F N J V H)
    (many_info ok a (x := fun _ => initial) F N J V (H.first F L))

theorem before_info (ok : Public P) (a : Uniform A) (M : Generated m)
    (F : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits j)) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => before P A (n i) (j i)) h := by
  have L := M.get F N
  have D := times F L ((cost_code ok).get F N)
  apply V19BootProofBind.byTest F (natLt F J L)
  · intro Y p eq
    have lt (i) : j (p i) < m (n (p i)) := of_decide_eq_true (eq i)
    have E := F.restrict p
    have T := H.restrict p
    have B := D.restrict p
    have Q := prefix_info ok a E (N.restrict p) (J.restrict p) T
    have V := (prefix_info ok a E (N.restrict p) (J.restrict p) (T.first E B)).value
    simp only [before, ite_eq_left (lt _)]
    apply V19BootProofBind.bind E B T Q
    exact emit_info a E (N.restrict p) (J.restrict p) V (T.rest E B)
  · intro Y p eq
    have ge (i) : ¬ j (p i) < m (n (p i)) := of_decide_eq_false (eq i)
    simp only [before, ite_eq_right (ge _)]
    exact ⟨literal (F.restrict p) [false], literal (F.restrict p) []⟩

theorem boot_uniform (ok : Public P) (a : Uniform A) (M : Generated m) :
    V19StringBoot.Uniform A.width (space P A) (boot P A) := by
  intro X r u n h F N H
  have one := number F 1
  have W := a.width.get F N
  have E := (bits_code M).get F N
  have S := V19BootProofAccess.tape F W E H
  let v := fun i => (fair (A.width (n i)) (space P A (n i))
    (bits (m (n i)))).value ((h i).take 1)
  have V := (V19BootProofAccess.tape F W E (H.first F one)).value
  have J := begin_index (v := v) M F N V
  unfold boot
  apply V19BootProofBind.bind F one H S
  exact before_info ok a M F N J (H.rest F one)

theorem boot_compile (ok : Public P) (a : Uniform A) (M : Generated m) :
    ∃ b : ∀ n, Boot (A.width n), WritesBoot id b ∧ ∀ n,
      (b n).run = ((boot P A n).run (ticks P n m) (blankState 0)).map
        (V19NPStreamRounds.read pair) :=
  V19StringBoot.begins A.width (space P A) (fun n => ticks P n m) (boot P A)
    a.width (space_code ok a M) (ticks_code ok M) (boot_valid a) (boot_uniform ok a M)

end
end OwfCommit.V19String
