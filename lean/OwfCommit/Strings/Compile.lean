import OwfCommit.Strings.Begin
import OwfCommit.Strings.Move
import OwfCommit.Strings.End

/-! One pair of finite machines handles all lengths and all admitted
transcripts. The opening procedure determines the extra memory width
used by the initial and intermediate calls. -/
namespace OwfCommit.StringCommitment

open WordAlgorithmGrowth (Poly)
open WordAlgorithmJoin (size)
open SharedOpeningProgram (Hardware)
open ArgumentImplementationCode (Block)
open ArgumentImplementationJobs (unary_room)
open ArgumentImplementationPad (extend)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

/-- Compile the sampled-position simulation into one hardware sender.
The extra register width is generated uniformly and the implementation
covers initialization, intermediate sends and the final opening test. -/
theorem compile_sampled_sender {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}
    (ok : Public P) (a : Uniform A) (M : Generated m) :
    ∃ B : Hardware, ∃ k : ℕ → ℕ, Generated k ∧ ∀ n,
      ∃ seed : Block (A.width n + k n), Implements P A n B (k n) seed := by
  obtain ⟨b,W,run⟩ := boot_compile ok a M
  obtain ⟨k,K,z,Z,score⟩ := write_end ok a M
  have startCode := ArgumentImplementationReserve.boot b W K
  have moves := write_move ok a M K
  have Q := parse ok a M (fun y : Middle P A => y.q) (fun y => y.lt.le)
  have R := parse ok a M (fun i : End P A => i.q) (fun _ => le_rfl)
  have J : Poly (fun y : Middle P A => y.n) (fun y => y.j) :=
    ((size (unary_room id) ok.rounds).restrict (fun y : Middle P A => y.n)).mono
      (fun y => y.lt.le)
  obtain ⟨B,first,send,last⟩ := StringController.controller startCode moves
    (fun y => y.pos) Q.fit J Z R.fit
  refine ⟨B,k,K,?_⟩
  intro n
  refine ⟨(ArgumentImplementationSeed.add (b n) (k n)).seed,(first n).allocate,?_,?_,?_⟩
  · apply (first n).run.trans
    rw [ArgumentImplementationSeed.run,run n]
    rfl
  · intro j q pos lt ρ
    let y : Middle P A := ⟨n,j,pos,lt,q⟩
    exact move_run a y B _ (send y) ρ
  · intro q ρ bit
    let i : End P A := ⟨n,q⟩
    exact (congrArg (fun t => OpeningMixture.score t P n bit)
      ((last i).run (extend (A.width n) (k n) ρ))).trans (score i ρ bit)

end
end OwfCommit.StringCommitment
