import OwfCommit.Strings.External.SignalCompileBase
import OwfCommit.Strings.External.SignalBoot

/-!
# Compilation with three independent draws

The first sender call samples a public input and a position. In the
last call another draw selects the total number of sessions.
-/
namespace OwfCommit.PublicLength

open LengthSession (Arms Generates)
open StringCommitment (Sender Uniform Public Generated End Middle write_move move_run parse)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmJoin (size)
open SharedOpeningProgram (Hardware)
open ArgumentImplementationCode (Block)
open ArgumentImplementationJobs (unary_room)
open ArgumentImplementationPad (extend)
open OpeningMixture (score)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 990000
set_option maxRecDepth 2800

variable {U : ℕ → ℕ}

theorem compile {P : BitProtocol} {A : Sender U}
    (ok : Public P) (a : Uniform A) (M : Generated U) (arm : Arms A) (G : Generates A arm) :
    ∃ B : Hardware, ∃ k : ℕ → ℕ, Generated k ∧ ∀ n,
      ∃ seed : Block (A.width n + k n), Implements P A arm n B (k n) seed := by
  obtain ⟨b,W,run⟩ := boot_compile ok a M
  obtain ⟨k,K,z,Z,finish⟩ := LengthTail.write_end ok a M arm G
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
    rw [ArgumentImplementationSeed.run,run n,PMF.map_bind]
    rfl
  · intro j q pos lt ρ
    let y : Middle P A := ⟨n,j,pos,lt,q⟩
    exact move_run a y B _ (send y) ρ
  · intro q ρ bit
    let i : End P A := ⟨n,q⟩
    exact (congrArg (fun t => score t P n bit)
      ((last i).run (extend (A.width n) (k n) ρ))).trans (finish i ρ bit)

end
end OwfCommit.PublicLength
