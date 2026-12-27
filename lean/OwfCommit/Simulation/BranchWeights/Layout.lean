import OwfCommit.Simulation.BranchWeights.LayoutCode
import OwfCommit.Simulation.BranchWeights.LayoutLabel
import OwfCommit.Simulation.Coherent.Stage

/-! A physical program realizing a uniformly compiled controller on a
power-of-two private register. Its forward circuit includes all initialization,
processing, uncomputation, and final match-bit operations. -/
namespace OwfCommit.SimulationBranchLayout

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open UniformWordMachine (Machine)
open CoherentSimulationShape (Setup workspace)
open CoherentSimulationLayout (stage conclude)
open CoherentSimulationReport (verdict)
open CoherentSimulationStage (Bounded ComputesPlan state)
open VerifierInputWalk (Steps)
open SimulatorCoinsInitShape (prepare)
open SimulationBranchLayoutCode (forward checked packet emit)
open SimulationBranchLayoutLabel (label)
open RoundSchedulePlan (Plan)
open SimulationBranchSpec (Realization)
open PhysicalWorkspace (Program)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Assembly

variable {d : ℕ} (B : Setup) (M : Machine) (width : B.p = Nat.clog 2 d)

/-- The physical width cast only identifies the controller's private wire
count with the canonical one required by the program type. -/
def W (width : B.p = Nat.clog 2 d) : Program d where
  bits := workspace B M
  positive := Nat.succ_pos _
  forward := (congrArg (fun p => Steps (p + workspace B M + 2)) width).mp (forward B M)

theorem valid (dim : 2^B.p = d) : (W B M width).Preserves := by
  obtain ⟨p,k,t,c,header⟩ := B
  change p = Nat.clog 2 d at width
  subst p
  apply PhysicalWorkspace.Program.checked
  exact checked ⟨Nat.clog 2 d,k,t,c,header⟩ M dim

theorem source_eq : RewindCompilerAssemble.source (W B M width) = packet B M := by
  obtain ⟨p,k,t,c,header⟩ := B
  change p = Nat.clog 2 d at width
  subst p
  rfl

variable (dim : 2^B.p = d) (P : Bits B.c → Plan d B.k)

/-- The initial placement, the controller steps, and the verdict are
combined on the same canonical addresses. -/
def realization (size : Bounded B P) (ok : ComputesPlan B M P) :
    Realization (W B M width) P B.t := by
  obtain ⟨p,k,t,c,header⟩ := B
  change p = Nat.clog 2 d at width
  subst p
  let S : Setup := ⟨Nat.clog 2 d,k,t,c,header⟩
  refine {
    f := state S M dim
    labels := label S M P
    init := prepare S M
    step := stage S M
    done := conclude S M
    forward_eq := ?_
    start_eq := ?_
    step_eq := fun x h lt => CoherentSimulationStage.one S M dim P x h lt ok size
    done_eq := ?_
    labels_inj := SimulationBranchLayoutLabel.injective S M P
    flag := fun x h _ => SimulationBranchLayoutLabel.flag S M P x h (Nat.succ_pos _)
    fits := fun x h lt V hv => (size.bound x h lt V hv).2.1
  }
  · exact (List.append_assoc (prepare S M) ((List.finRange t).flatMap (stage S M))
      (conclude S M)).symm
  · exact SimulatorCoinsInitShape.canonical M dim k t c header (forward S M)
  · intro x h len
    rw [state,len]
    exact verdict S M dim x len _ (ok.done x h len)

end Assembly

theorem source {X : Type} {r d : X → ℕ} {u : X → Word}
    (B : X → Setup) (M : Machine) (width : ∀ x, (B x).p = Nat.clog 2 (d x)) (input : Fits r u)
    (P : Computes r u (digits fun x => (B x).p))
    (K : Computes r u (digits fun x => (B x).k))
    (T : Computes r u (digits fun x => (B x).t))
    (C : Computes r u (digits fun x => (B x).c))
    (H : Computes r u (fun x => (B x).header)) :
    Computes r u (fun x => RewindCompilerAssemble.source (W (B x) M (width x))) :=
  (emit B M input P K T C H).output fun x => (source_eq (B x) M (width x)).symm

end
end OwfCommit.SimulationBranchLayout
