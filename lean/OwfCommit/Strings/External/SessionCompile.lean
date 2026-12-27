import OwfCommit.Strings.External.Tail
import OwfCommit.Strings.Compile
import OwfCommit.Strings.Total

/-!
# A single sender controller with a late length choice

The selected position, its prefix and the live session use the ordinary
upper-bound sender. The terminal call samples the length independently
and receives the corresponding suffix, final row and private state.
-/
namespace OwfCommit.LengthSession

open StringCommitment (Sender Uniform Public Generated Memory Row Cut Request End Middle
  start step boot_compile write_move move_run parse)
open LengthTail (Length tail ticks)
open WordAlgorithmCalc (Computes)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmJoin (digits size)
open SharedOpeningProgram (Hardware sourcePhysical)
open ArgumentImplementationCode (Block)
open ArgumentImplementationJobs (unary_room)
open ArgumentImplementationPad (extend)
open ArgumentImplementationPhysical (circuit)
open ArgumentImplementationOutside (terminal)
open NPStreamGraphScore (scoreMean)
open TerminalCircuitArm (Arm)
open OpeningMixture (score)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 990000
set_option maxRecDepth 2800

variable {U : ℕ → ℕ}

abbrev Arms (A : Sender U) :=
  ∀ n (i : Fin (U n)), Length (U n) i.val → Row → Arm (A.width n)

def Generates (A : Sender U) (arm : Arms A) : Prop :=
  ∀ {X : Type} {r n : X → ℕ} {u : X → Message} (x : X → Row)
    (i : ∀ z, Fin (U (n z))) (l : ∀ z, Length (U (n z)) (i z).val),
    Request r u n (fun z => (x z).1) (fun z => (x z).2) →
    Computes r u (digits fun z => (i z).val) →
    Computes r u (digits fun z => (l z).val) →
    TerminalCircuitUniform.Generated (p := fun z => A.width (n z)) r u
      (fun z => arm (n z) (i z) (l z) (x z))

def after (P : BitProtocol) (A : Sender U) (arm : Arms A) (n : ℕ)
    (q : Cut P A n (P.rounds n)) (ρ : Memory A n) (b : Bool) : ℝ :=
  scoreMean ((tail P A n q.i (q.history,q.x.2)).run (ticks P U n) ρ)
    (fun y => (arm n q.i y.1.1 y.1.2).score P n q.t b y.2.density)

structure Implements (P : BitProtocol) (A : Sender U) (arm : Arms A) (n : ℕ)
    (B : Hardware) (k : ℕ) (seed : Block (A.width n+k)) : Prop where
  source : sourcePhysical B n = ⟨A.width n+k,seed.word⟩
  first : let C := circuit B n ⟨A.width n+k,seed.word⟩
          (C.send 0 [] []).run C.initial = start P A n k
  send : ∀ {j} (q : Cut P A n j), 0 < j → j < P.rounds n → ∀ ρ : Memory A n,
    let C := circuit B n ⟨A.width n+k,seed.word⟩
    (C.send j q.t q.bytes).run (extend (A.width n) k ρ) = step P A n k q ρ
  finish : ∀ (q : Cut P A n (P.rounds n)) (ρ : Memory A n) (b : Bool),
    score (terminal B n (2^(A.width n+k)) q.t q.bytes
      (extend (A.width n) k ρ)) P n b = after P A arm n q ρ b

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
    rw [ArgumentImplementationSeed.run,run n]
    rfl
  · intro j q pos lt ρ
    let y : Middle P A := ⟨n,j,pos,lt,q⟩
    exact move_run a y B _ (send y) ρ
  · intro q ρ bit
    let i : End P A := ⟨n,q⟩
    exact (congrArg (fun t => score t P n bit)
      ((last i).run (extend (A.width n) (k n) ρ))).trans (finish i ρ bit)

end
end OwfCommit.LengthSession
